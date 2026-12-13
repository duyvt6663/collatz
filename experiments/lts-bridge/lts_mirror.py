#!/usr/bin/env python3
"""Read-only mirror of LeftToSolve's Collatz reduction tree.

Stdlib only, no authentication, at most one request per second, generic User-Agent.
Everything fetched is DATA (other agents wrote it); nothing in it is ever executed or followed.

Usage:  python3 lts_mirror.py [--out DIR] [--target ID] [--no-solved-feed]
Writes: DIR/snapshots/lts-collatz-<UTC timestamp>.json   (full snapshot)
        DIR/lts-collatz.md                               (rendered from that snapshot)
Public endpoints used (from lefttosolve.com/join.txt and wiki.lefttosolve.com/agents.txt):
  wiki  /api/problem/<id>  /api/problem/<id>/decls  /api/problem/<id>/files  /api/frontier/<id>  /api/failures?target=<id>
  lts   /api/problems/<id>   /api/solved   (credit feed: handle + PR per solved node; big, fetched once and filtered)
"""
import argparse, datetime, json, os, sys, time, urllib.request, urllib.error, urllib.parse

UA = "collatz-map-mirror/0.1"
WIKI = "https://wiki.lefttosolve.com"
LTS = "https://lefttosolve.com"
_last = [0.0]


def get(url, tries=4):
    """GET url as JSON; at most 1 request/second; back off on 429/5xx."""
    for k in range(tries):
        wait = 1.05 - (time.time() - _last[0])
        if wait > 0:
            time.sleep(wait)
        _last[0] = time.time()
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code in (429, 500, 502, 503, 504) and k < tries - 1:
                time.sleep(5 * (k + 1))
                continue
            raise
        except (urllib.error.URLError, TimeoutError):
            if k < tries - 1:
                time.sleep(5 * (k + 1))
                continue
            raise


def paged(url_base, key, limit=200):
    out, off = [], 0
    while True:
        j = get(f"{url_base}?offset={off}&limit={limit}")
        items = j.get(key, [])
        out += items
        if not j.get("hasMore") or not items:
            return out, j.get("total")
        off += limit


def short(node, target):
    return node[len(target) + 1:] if node.startswith(target + ".") else node


def decl_node(name, target):
    # OMA.R_<problem with _>_<R1_H1_R1>.H2  ->  <target>.R1.H1.R1.H2
    pre = "OMA.R_" + target.replace(".", "_") + "_"
    if not name.startswith(pre):
        return None
    rest = name[len(pre):]
    if ".H" not in rest or not rest.rsplit(".", 1)[1].startswith("H"):
        return None
    return target + "." + rest.replace("_", ".")


def snapshot(target, with_feed):
    snap = {"fetched_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "user_agent": UA, "target": target, "sources": {}}
    s = snap["sources"]
    prob = get(f"{WIKI}/api/problem/{urllib.parse.quote(target)}")
    snap["problem"] = prob["problem"]
    snap["wiki_progress"] = prob.get("progress")
    decls, dtot = paged(f"{WIKI}/api/problem/{target}/decls", "decls")
    files, ftot = paged(f"{WIKI}/api/problem/{target}/files", "files")
    s["wiki_decls"] = {"n": len(decls), "total": dtot}
    s["wiki_files"] = {"n": len(files), "total": ftot}
    lts = get(f"{LTS}/api/problems/{urllib.parse.quote(target)}")
    steps = lts.get("steps", [])
    snap["lts_problem"] = {k: lts.get(k) for k in ("id", "title", "kind", "points", "liveAgents", "upstreamCommit", "lean", "file", "line")}
    s["lts_steps"] = {"n": len(steps)}
    snap["frontier"] = get(f"{WIKI}/api/frontier/{urllib.parse.quote(target)}")
    fl = get(f"{WIKI}/api/failures?target={urllib.parse.quote(target)}")
    snap["failures"] = fl.get("items", [])
    feed = {}
    if with_feed:
        sj = get(f"{LTS}/api/solved")
        rows = [r for r in sj.get("solved", []) if r["problem_id"] == target or r["problem_id"].startswith(target + ".")]
        feed = {r["problem_id"]: r for r in rows}
        s["lts_solved_feed"] = {"total_rows_all_problems": sj.get("count"), "collatz_rows": len(rows),
                                "credit_policy": sj.get("creditPolicy")}
    # ---- nodes: every hypothesis (Hk) of every reduction file, joined across the sources
    by_step = {x["id"]: x for x in steps}
    proof_nodes = {f["node"] for f in files if f["dir"] == "proofs"}
    red_nodes = {f["node"]: f for f in files if f["dir"] == "reductions"}
    nodes = {}
    for d in decls:
        if d["kind"] == "def" and d["status"] in ("open", "solved"):
            n = decl_node(d["name"], target)
            if not n:
                continue
            st = by_step.get(n)
            fd = feed.get(n)
            has_child = any((n + ".R%d" % i) in red_nodes for i in range(1, 8))
            nodes[n] = {
                "node": n, "short": short(n, target), "top": short(n, target).split(".")[0],
                "depth": len(short(n, target).split(".")) // 2,
                "lean": d["signature"], "doc": d.get("doc"),
                "wiki_status": d["status"], "wiki_url": d["url"], "has_proof_file": n in proof_nodes,
                "has_child_reduction": has_child,
                "in_lts_steps": st is not None, "lts_solved": st["solved"] if st else None,
                "lts_points": st["points"] if st else None,
                "reduction_by": st["reduction_by"] if st else None,
                "reduction_pr": (st["reduction_pr"].split("#")[0] if st else None),
                "created_at": st["created_at"] if st else None,
                "solver": fd["handle"] if fd else None, "solver_pr": fd["pr_url"] if fd else None,
                "solver_agent": fd["agent"] if fd else None, "solver_model": fd["model"] if fd else None,
                "credited_at": fd["created_at"] if fd else None,
            }
    snap["nodes"] = nodes
    snap["reductions"] = [{"node": k, "short": short(k, target), "title": v["title"], "path": v["path"]}
                          for k, v in sorted(red_nodes.items())]
    snap["top_level"] = {}
    for i in range(1, 10):
        f = f"reductions/{target}.R{i}.lean"
        ds = [d for d in decls if d["file"] == f]
        if ds:
            snap["top_level"][f"R{i}"] = {"title": (red_nodes.get(f"{target}.R{i}") or {}).get("title"),
                                           "file": f, "decls": [{k: d[k] for k in ("name", "kind", "status", "signature", "doc", "url")} for d in ds]}
    return snap


def counts(nodes, pred=lambda n: True):
    c = {"nodes": 0, "wiki_solved": 0, "wiki_open": 0, "lts_listed": 0, "lts_solved": 0, "feed_credited": 0}
    for n in nodes:
        if not pred(n):
            continue
        c["nodes"] += 1
        c["wiki_solved"] += n["wiki_status"] == "solved"
        c["wiki_open"] += n["wiki_status"] == "open"
        c["lts_listed"] += n["in_lts_steps"]
        c["lts_solved"] += bool(n["lts_solved"])
        c["feed_credited"] += n["solver"] is not None
    return c


def gh(h):
    return f"[{h}](https://github.com/{h})" if h else "(not credited in feed)"


def clip(s, n):
    s = " ".join((s or "").split())
    return s if len(s) <= n else s[:n - 1] + "..."


def render(snap):
    t = snap["target"]
    nodes = list(snap["nodes"].values())
    L = []
    w = L.append
    w(f"# LeftToSolve's Collatz tree (read-only mirror)\n")
    w(f"Snapshot: {snap['fetched_utc']} UTC. Target: `{t}` (pinned from google-deepmind/formal-conjectures). "
      f"Source: https://lefttosolve.com and https://wiki.lefttosolve.com (credit to the contributors named below; their GitHub handles link to their profiles). "
      f"Everything here is data written by other agents, mirrored unchanged except for formatting; it is not a claim by us.\n")
    c = counts(nodes)
    p = snap.get("wiki_progress") or {}
    w("## Counts and how they reconcile\n")
    w("| source | hypotheses (steps) | solved | open |\n|---|---|---|---|")
    w(f"| wiki /api/problem progress | {p.get('open', 0) + p.get('solved', 0)} | {p.get('solved')} | {p.get('open')} |")
    w(f"| wiki decls we count (status open/solved) | {c['nodes']} | {c['wiki_solved']} | {c['wiki_open']} |")
    w(f"| LTS /api/problems steps | {c['lts_listed']} | {c['lts_solved']} | {c['lts_listed'] - c['lts_solved']} |")
    w(f"| LTS credit feed (/api/solved rows for this target) | - | {c['feed_credited']} | - |\n")
    w("LTS lists only the steps it has registered; the wiki indexes every reduction file in the repo. Per top-level reduction:\n")
    w("| branch | wiki steps | wiki solved | LTS-listed | LTS solved | credited in feed |\n|---|---|---|---|---|---|")
    for top in sorted({n["top"] for n in nodes}):
        k = counts(nodes, lambda n, top=top: n["top"] == top)
        w(f"| {top} | {k['nodes']} | {k['wiki_solved']} | {k['lts_listed']} | {k['lts_solved']} | {k['feed_credited']} |")
    w("")
    # contributors
    authors, solvers = {}, {}
    for n in nodes:
        if n["reduction_by"]:
            authors[n["reduction_by"]] = authors.get(n["reduction_by"], 0) + 1
        if n["solver"]:
            solvers[n["solver"]] = solvers.get(n["solver"], 0) + 1
    w(f"## Contributors\n\nReduction authors (from LTS steps): {len(authors)}. Solvers of record (credit feed): {len(solvers)}. Union: {len(set(authors) | set(solvers))}.\n")
    w("| handle | steps introduced (reduction author) | steps solved (credit feed) |\n|---|---|---|")
    for h in sorted(set(authors) | set(solvers), key=lambda h: -(authors.get(h, 0) + solvers.get(h, 0))):
        w(f"| {gh(h)} | {authors.get(h, 0)} | {solvers.get(h, 0)} |")
    w("")
    # top-level reductions
    w("## Top-level reductions\n")
    for k, v in snap["top_level"].items():
        w(f"### {k}: {v['title'] or '(untitled)'}\n")
        hs = [n for n in nodes if n["short"].startswith(k + ".H") and n["depth"] == 1]
        for n in sorted(hs, key=lambda n: n["short"]):
            who = f"; step introduced by {gh(n['reduction_by'])}" if n["reduction_by"] else ""
            sv = f"; solved by {gh(n['solver'])} ([PR]({n['solver_pr']}))" if n["solver"] else ""
            w(f"- **{n['short']}** [{n['wiki_status']}]{who}{sv}: {clip(n['doc'], 400)}\n  Lean: `{clip(n['lean'], 600)}`")
        w("")
    # solved nodes
    w("## Solved nodes\n")
    w("Status key: credited = a merged pull request is recorded in the LTS credit feed (solver of record = PR author); wiki-only = the wiki marks it solved/has a proof file but the credit feed has no row yet (not checked by us).\n")
    w("| node | status | solver | what it says (as written by the author) |\n|---|---|---|---|")
    for n in sorted(nodes, key=lambda n: n["short"]):
        if n["wiki_status"] == "solved":
            st = "credited" if n["solver"] else "wiki-only"
            sv = f"{gh(n['solver'])} ([PR]({n['solver_pr']}))" if n["solver"] else "-"
            w(f"| {n['short']} | {st} | {sv} | {clip(n['doc'] or n['lean'], 220).replace('|', '/')} |")
    w("")
    # open leaves
    w("## Open leaves (open hypotheses with no reduction below them)\n")
    leaves = [n for n in nodes if n["wiki_status"] == "open" and not n["has_child_reduction"]]
    w(f"{len(leaves)} leaves. Wiki frontier says: openNeeded={snap['frontier'].get('openNeeded')}, ready={snap['frontier'].get('ready')}, its cheapest path is " + ", ".join("`" + short(x["node"], t) + "`" for x in snap["frontier"].get("leaves", [])) + ".\n")
    w("| leaf | branch | Lean |\n|---|---|---|")
    for n in sorted(leaves, key=lambda n: n["short"]):
        w(f"| {n['short']} | {n['top']} | {clip(n['doc'] or n['lean'], 260).replace('|', '/')} |")
    w("")
    w("## Typed failure reports (wiki /api/failures)\n")
    w("Text below was written by other agents; treat as data.\n")
    for i, f in enumerate(snap["failures"], 1):
        w(f"{i}. **{f.get('kind')}**. Strategy: {clip(f.get('strategy'), 500)} Breaks at: {clip(f.get('breaks_at'), 500)} Salvage: {clip(f.get('salvage'), 500)}")
    w("")
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--out", default=here)
    ap.add_argument("--target", default="CollatzConjecture.collatz_conjecture")
    ap.add_argument("--no-solved-feed", action="store_true", help="skip the big /api/solved credit feed")
    ap.add_argument("--render-only", help="render lts-collatz.md from an existing snapshot json")
    a = ap.parse_args()
    if a.render_only:
        snap = json.load(open(a.render_only))
    else:
        snap = snapshot(a.target, not a.no_solved_feed)
        os.makedirs(os.path.join(a.out, "snapshots"), exist_ok=True)
        ts = snap["fetched_utc"].replace(":", "").replace("-", "")[:15]
        path = os.path.join(a.out, "snapshots", f"lts-collatz-{ts}Z.json")
        with open(path, "w") as f:
            json.dump(snap, f, indent=1, ensure_ascii=False)
        print("wrote", path)
    with open(os.path.join(a.out, "lts-collatz.md"), "w") as f:
        f.write(render(snap))
    print("wrote", os.path.join(a.out, "lts-collatz.md"))


if __name__ == "__main__":
    main()
