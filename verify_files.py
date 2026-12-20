from pathlib import Path
import hashlib
root=Path(__file__).resolve().parent
rows=(root/'SHA256SUMS').read_text('utf8').splitlines()
seen=set()
for row in rows:
    h,f=row.split('  ',1)
    p=(root/f).resolve()
    if root not in p.parents or f in seen or hashlib.sha256(p.read_bytes()).hexdigest()!=h:
        raise ValueError(f)
    seen.add(f)
print('Verified',len(seen),'files.')
