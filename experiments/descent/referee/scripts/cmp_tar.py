"""Compare an installed toolchain with the members of its release tar (read from stdin). Hashes only."""
import hashlib, os, sys, tarfile
root = sys.argv[1]
same = diff = missing = links = 0
seen = set(); bad = []
with tarfile.open(fileobj=sys.stdin.buffer, mode='r|') as t:
    for m in t:
        rel = m.name.split('/', 1)[1] if '/' in m.name else ''
        if not rel:
            continue
        seen.add(rel)
        p = os.path.join(root, rel)
        if m.isfile():
            h = hashlib.sha256()
            f = t.extractfile(m)
            while True:
                b = f.read(1 << 20)
                if not b: break
                h.update(b)
            if not os.path.isfile(p) or os.path.islink(p):
                missing += 1; bad.append(('MISSING', rel)); continue
            g = hashlib.sha256()
            with open(p, 'rb') as q:
                while True:
                    b = q.read(1 << 20)
                    if not b: break
                    g.update(b)
            if g.digest() == h.digest(): same += 1
            else: diff += 1; bad.append(('DIFF', rel))
        elif m.issym() or m.islnk():
            links += 1
            if not os.path.lexists(p): bad.append(('MISSING-LINK', rel))
extra = []
for dp, dn, fn in os.walk(root):
    for f in fn:
        rel = os.path.relpath(os.path.join(dp, f), root)
        if rel not in seen: extra.append(rel)
print(f'regular files in archive: {same+diff+missing}; identical on disk: {same}; different: {diff}; missing: {missing}; links: {links}; files on disk not in archive: {len(extra)}')
for b in bad[:15]: print(' ', b)
for e in sorted(extra)[:15]: print('  EXTRA', e)
