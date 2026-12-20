# Compile every Lean file of the archive in import order, each `lean` process inside the no-network,
# no-home sandbox. No lakefile is shipped, so the files are compiled directly (what Lake does underneath).
import os, re, subprocess, sys, time, concurrent.futures as cf
SCR = os.environ['SCR']
W = SCR + '/c09'
SRC, OUT = W + '/x', W + '/lib'
TOOL = SCR + '/mazur/lean-4.30.0-rc2/bin'
PK = SCR + '/mazur/assembled/.lake/packages'
LP = ':'.join(f'{PK}/{p}/.lake/build/lib/lean' for p in
              ['Cli', 'batteries', 'Qq', 'aesop', 'proofwidgets', 'importGraph', 'LeanSearchClient', 'plausible', 'mathlib']) + ':' + OUT
env = dict(os.environ, PATH=TOOL + ':/usr/bin:/bin', LEAN_PATH=LP, HOME=W + '/fakehome')
OPTS = ['-D', 'autoImplicit=false', '-D', 'relaxedAutoImplicit=false', '-D', 'pp.unicode.fun=true']
mods = {}
for top in ['Erdos1135', 'FormalConjectures']:
    for root, _, fs in os.walk(os.path.join(SRC, top)):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(root, f)
                mods[os.path.relpath(p, SRC)[:-5].replace('/', '.')] = p
imp = re.compile(r'^(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)', re.M)
deps = {m: [d for d in imp.findall(open(p).read()) if d in mods] for m, p in mods.items()}
log = open(W + '/logs/build.log', 'w')
def comp(m):
    o = os.path.join(OUT, *m.split('.')) + '.olean'
    os.makedirs(os.path.dirname(o), exist_ok=True)
    t = time.time()
    r = subprocess.run(['sandbox-exec', '-f', SCR + '/mazur/scripts/build.sb', 'lean', *OPTS, '-o', o, mods[m]],
                       env=env, capture_output=True, text=True, cwd=SRC)
    return m, r.returncode, time.time() - t, r.stdout + r.stderr
done, pending, running, t0 = {}, set(mods), {}, time.time()
log.write(f'START {time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())} modules={len(mods)}\n'); log.flush()
with cf.ThreadPoolExecutor(12) as ex:
    while pending or running:
        for m in sorted(pending):
            if all(done.get(d) == 0 for d in deps[m]):
                running[ex.submit(comp, m)] = m; pending.discard(m)
            elif any(d in done and done[d] != 0 for d in deps[m]):
                done[m] = 99; pending.discard(m); log.write(f'SKIP {m}\n'); log.flush()
        if not running: break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for f in fin:
            m, rc, dt, out = f.result(); done[m] = rc; del running[f]
            w = out.count('warning:'); s = 'sorry' in out
            log.write(f"{'OK  ' if rc == 0 else 'FAIL'} {m} {dt:.0f}s warnings={w}{' USES_SORRY' if s else ''}\n")
            if rc != 0: log.write(out[:2500] + '\n')
            if out.strip(): open(W + '/logs/out-' + m + '.txt', 'w').write(out)
            log.flush()
ok = sum(1 for v in done.values() if v == 0)
log.write(f'BUILD_DONE ok={ok} failed_or_skipped={len(mods) - ok} total={len(mods)} wall={time.time() - t0:.0f}s\n'); log.close()
