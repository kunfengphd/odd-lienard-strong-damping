"""Independent bit decoding and negative controls on the exported certificate."""
from pathlib import Path
from fractions import Fraction as Q
from struct import pack,unpack
from tempfile import TemporaryDirectory
import re
from trace8 import audit
if not __debug__:raise RuntimeError("keep assertions enabled")
data=Path("positive/witness.txt").read_text("ascii").splitlines()
def word(z):
    return Q(unpack(">d",pack(">Q",z))[0])
def independent():
    index=0
    for i in range(1,35):
        s=Path("lean/T4W%02d.lean"%i).read_text("utf8")
        a,b=map(int,re.search(r"check (\d+) (\d+) 0",s).groups())
        for count,number in re.findall(r"\.leaf (\d+) (0x[0-9a-f]+)",s):
            p=int(number,16)
            for _ in range(int(count)):
                values=[]
                for bits in (24,24,10,2,67,66):
                    p,c=divmod(p,2**bits)
                    values.append(c)
                start,lo,hi,l,r,g,n,tag,X,Y=map(int,data[index].split())
                assert (a,b)==(start,hi)
                assert values==[l,r,lo,tag,word(X)*2**64+2**66,word(Y)*2**64]
                index+=1
            assert p==0
    assert index==len(data)==35368
    print("Independent decoding agrees on all",index,"records.")
def perturb():
    def ratio(row):
        p=row.split()
        p[8]=p[9]
        return " ".join(p)
    def shift(row):
        p=row.split()
        p[3]=str(int(p[3])+1)
        return " ".join(p)
    with TemporaryDirectory(prefix="t4-perturb-") as td:
        def reject(label,rows):
            f=Path(td)/"changed.txt"
            f.write_text("\n".join(rows)+"\n","ascii")
            try:audit(f)
            except AssertionError:
                print("Rejected",label)
                return
            raise AssertionError("accepted mutation "+label)
        reject("a missing last record",data[:-1])
        reject("a gap of one lattice step",[shift(data[0])]+data[1:])
        i=next(i for i,s in enumerate(data) if s.split()[7]=="2")
        reject("an upper bound equal to its target",data[:i]+[ratio(data[i])]+data[i+1:])
if __name__=="__main__":
    independent()
    audit()
    perturb()
