"""Check the polynomial certificates with integer arithmetic only.

Print summary rows, or use --full to emit every nonzero coefficient.
The shorter proof uses 28 gaps. A second partition checks all 210
direct comparisons on the charts suggested in the problem.
"""
import sys
from collections import defaultdict
from math import prod
from exact import basis, keys, graphs

class Poly(dict):
    """Sparse polynomial in x,y over Z."""
    def __init__(self, a):
        super().__init__({(0,0):a} if isinstance(a,int) else a)
    def __add__(self, b):
        c = defaultdict(int,self)
        for i,v in Poly(b).items():
            c[i] += v
        return Poly(c)
    __radd__ = __add__
    def __mul__(self, b):
        c = defaultdict(int)
        for (i,j),v in self.items():
            for (a,b0),w in Poly(b).items():
                c[i+a,j+b0] += v*w
        return Poly(c)
    __rmul__ = __mul__
    def __sub__(self,b):
        return self + (-1)*b
    def __rsub__(self,b):
        return b + (-1)*self
    def __pow__(self,i):
        return prod([self]*i, start=Poly(1))

x,y = Poly({(1,0):1}),Poly({(0,1):1})

def scaled(n,k):
    b = [k**(4-r)*prod(k-i for i in range(3,v))*prod(n-i for i in range(v,8))
         for r,v in keys]
    return {t:sum(c*z for c,z in zip(row,b)) for t,row in basis.items()}

def direct(name,n,k,winner):
    p = scaled(n,k)
    for t in graphs:
        if t != winner:
            yield f"{name}.{winner}-{t}",p[winner]-p[t]

def compact():
    yield from direct("L",8+4*x+y,3+3*x,"star")
    p = scaled(8+x+y,8+x)
    for t in ["cycle","fork"]:
        yield "B."+t,p["paw"]+p["triE"]-2*p[t]
    for t in ["path","clawE"]:
        yield "B."+t,p["triE"]-p[t]
    for t in ["pathE","twoP3"]:
        yield "B."+t,2*p["triE"]+p["match"]-3*p[t]
    yield "B.wedge2",p["triE"]+2*p["match"]-3*p["wedge2"]
    for name,n,k,pairs in [
        ("A",11+4*x+y,8+3*x,[("star","paw")]),
        ("B0",11+4*x+y,9+3*x,[("paw","triE"),("triE","match")]),
        ("B2",9+4*x+y,7+3*x+y,[("paw","star")]),
        ("B3",20+4*x+y,15+3*x+y,[("paw","star")]),
        ("C",12+4*x+y,10+3*x+y,[("triE","paw")]),
        ("C1",20+4*x,16+3*x,[("triE","match")]),
        ("D",13+4*x+y,11+3*x+y,[("match","triE")]),
        ("E",8+4*x+y,8+3*x+y,[("match",t) for t in ("triE","paw","star")])]:
        p = scaled(n,k)
        for t,u in pairs:
            yield f"{name}.{t}-{u}",p[t]-p[u]

def original():
    # Replacing both original variables by three times themselves clears
    # the denominators of the first chart without altering coefficient signs.
    yield from direct("k>=14",19+4*x+y,14+3*x,"star")
    for k in range(3,14):
        yield from direct(f"k={k}",max(17,(4*k+3)//3)+x,k,"star")
    yield from direct("a>=3",17+4*x+y,14+3*x+y,"match")
    for a in range(3):
        yield from direct(f"a={a}",17+x,17-a+x,"match")
    for d in range(-1,4):
        a = (17+d)//4+x
        n = 3-d+4*a
        yield from direct(f"D={d}",n,n-a,"paw" if d >= 0 else "triE")

def verify(make,count,show):
    data = list(make())
    assert len(data) == count
    for tag,p in data:
        terms = sorted((i,j,c) for (i,j),c in p.items() if c)
        assert min(c for _,_,c in terms) > 0 and p.get((0,0),0)>0,tag
        if show:
            print(f"{tag:22s} {p[0,0]:10d} {len(terms):3d} {min(c for _,_,c in terms):4d}")
        if "--full" in sys.argv:
            print(tag,terms)
    print(f"{make.__name__}: {count} strictly positive constants; "
          f"{sum(sum(v!=0 for v in p.values()) for _,p in data)} positive coefficients; no negatives.")

if __name__ == "__main__":
    print("Gap                      constant   #   min+")
    verify(compact,28,True)
    verify(original,210,False)
