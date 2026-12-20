if not __debug__: raise RuntimeError("Run without -O")
"""Integer enclosures on u=j/K; B denotes the fixed point denominator."""
from pathlib import Path
K=512
B=2**48
def ceil(a,b):return (a+b-1)//b
def mul(x,y):return x*y//B
def M(x,y):return ceil(x*y,B)
def div(x,y):return x*B//y
def D(x,y):return ceil(x*B,y)
def root(a,b):
    x,y=0,4*B
    while y-x>1:
        m=(x+y)//2
        if m**17*b<=a*B**17:x=m
        else:y=m
    return x
def expneg(x,up):
    y=B+ x//1024 if up else max(B-ceil(x,1024),0)
    for j in range(10):
        y=mul(y,y)
        if y>B*B and up:return 1
    return D(B,y) if up else y
def weights():
    for j in range(K-1):
        lo=min(B,root(K-j-1,j+1))//(K-j)
        hi=ceil(max(B,root(K-j,j)+1),K-j-1) if j else ceil(17*(root(K,1)+1),16*(K-1))
        yield j*B//K,(j+1)*B//K,lo,hi
weights=list(weights())
def row(a,b):
    dl=du=gl=gu=xl=xh=ii=0
    for u,v,lo,hi in weights:
        low=B+mul(u,dl)
        du+=D(D(hi,a),low)
        high=B+M(v,du)
        dl+=div(div(lo,b),high)
        xh+=D(expneg(gl,True),mul(low,low))
        gu+=D(M(v,D(hi,a)),mul(low,low))
        gl+=div(mul(u,div(lo,b)),M(high,high))
        y=div(expneg(gu,False),high)
        xl+=div(y,high)
        ii+=mul(u,div(mul(y,y),high))
    xl//=K
    xh=min(B,ceil(xh+B,K))
    ii//=K
    assert 0<=xl<=xh<=B
    vlo=xl+(84*(a+max(0,xl-ceil(B,17)))//100 if a>=B else 0)
    vhi=b+2*xh+B//16
    return vlo,vhi,xh,ii
def supply():
    a=B//8
    while a<512*B:
        b=101*a//100
        yield row(a,b)
        a=b
def header():
    rows=list(supply())
    vals=[]
    for j in range(64,64*64+1):
        v=j*B//64
        l=354*B//100
        for lo,hi,x,i in rows:
            if hi>=v:l=min(l,mul(B-x,max(lo,v))+mul(x,x)//2+3*i)
        vals.append(l*2**24//B-1)
    assert all(x<=y for x,y in zip(vals,vals[1:]))
    file=Path(__file__).with_name('incoming.h')
    data='// Regenerate with python -B make_incoming.py\n#pragma once\ninline double incoming(double Vmin, int){\n  static const int data[]={\n'
    for i in range(0,len(vals),12):data+=','.join(map(str,vals[i:i+12]))+',\n'
    data+='  };\n  if(!(Vmin>=1.))return 0.;\n  return data[(Vmin>=64.?4096:int(64.*Vmin))-64]*0x1p-24;\n}\n'
    file.write_text(data,encoding='ascii')
    print(len(rows),'rows,',len(vals),'thresholds')
    for v in [1,1.5,2,3,4,5,6,8,10,15,20,24,32,48,64]:print(v,vals[int(v*64)-64]/2**24)
if __name__=='__main__':header()
