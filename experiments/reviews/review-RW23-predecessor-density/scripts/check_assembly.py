# Independent byte check: every file of the assembled tree must equal the same-path member of one of the two
# published archives (as extracted), and every .lean file must come from exactly one of them.
import hashlib, os, sys, json
asm, sup, base = sys.argv[1:4]
def sha(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
n=0; from_sup=0; from_base=0; other=[]; lean=0
for root,_,fs in os.walk(asm):
    for f in fs:
        p=os.path.join(root,f); rel=os.path.relpath(p,asm); n+=1
        if rel.endswith('.lean'): lean+=1
        s=os.path.join(sup,rel); b=os.path.join(base,rel)
        if os.path.isfile(s) and sha(s)==sha(p): from_sup+=1
        elif os.path.isfile(b) and sha(b)==sha(p): from_base+=1
        else: other.append(rel)
print(json.dumps(dict(files=n, lean_files=lean, identical_to_supplement=from_sup, identical_to_baseline=from_base, neither=other)))
