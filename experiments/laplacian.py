"""Independent fourth-order audit via principal minors, not the forest sieve.

Set z=1/n and 4kz=3+(3-D)z. Keep degrees 0 through 4 in z.
The normalized spanning-tree count for deletion graph F on the k-set
is det(I-L(F)/k), by the Matrix-Tree theorem. We use the coefficients
of this determinant, weighted by the exact sampling law on the support.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod
from degree_bounds import candidates, fourth, triple_score

def polyadd(p,q):
    return [a+b for a,b in zip(p,q)]

def polymul(p,q):
    return [sum(p[i]*q[j-i] for i in range(j+1)) for j in range(5)]

def linear(a,b):
    return [a,b,0,0,0]

def product(ps):
    t = linear(1,0)
    for p in ps:
        t = polymul(t,p)
    return t

def series(p,q):
    a = []
    for j in range(5):
        a.append(Fraction(p[j]-sum(q[i]*a[j-i] for i in range(1,j+1)), q[0]))
    return tuple(a)

def elementary(E,I,j):
    """Sum all principal j-minors of the selected Laplacian by Leibniz."""
    entries = {(a,b):0 for a in I for b in I}
    for a,b in E:
        if a in I and b in I:
            entries[a,a] += 1
            entries[b,b] += 1
            entries[a,b] -= 1
            entries[b,a] -= 1
    value = 0
    for subset in combinations(I,j):
        for perm in permutations(subset):
            inv = sum(a>b for a,b in combinations(perm,2))
            value += (-1)**inv * prod(entries[a,b] for a,b in zip(subset,perm))
    return value

def minors(m,t,l,j):
    """Sum elementary symmetric functions of the eigenvalues over l-sets."""
    if j == 0:
        return comb(support(m,t),l)
    if t=="M":
        # Each fully sampled edge has its one nonzero eigenvalue 2.
        return (2**j * comb(m,j)*comb(2*m-2*j,l-2*j)) if l>=2*j else 0
    if t=="S":
        # With the centre and b=l-1 leaves present, nonzero eigenvalues
        # are 1 (b-1 times) and b+1 (once).
        if l<2:
            return 0
        b = l-1
        return comb(m,b)*(comb(b-1,j)+(b+1)*comb(b-1,j-1))
    E = candidates(m)[t]
    return sum(elementary(E,I,j) for I in combinations(range(support(m,t)),l))

def support(m,t):
    if t=="S":
        return m+1
    if t=="M":
        return 2*m
    return len(set().union(*candidates(m)[t]))

def expansion(m,t,D):
    v = support(m,t)
    one = linear(1,0)
    a,b,den = [one],[one],[one]
    for i in range(v):
        a.append(polymul(a[-1],linear(3,3-D-4*i)))
        b.append(polymul(b[-1],linear(1,D-3-4*i)))
        den.append(polymul(den[-1],linear(4,-4*i)))
    # The determinant terms (-1/k)^j use the common denominator (4kz)^4.
    factors = [product([linear(0,-4)]*j + [linear(3,3-D)]*(4-j)) for j in range(5)]
    above = [0]*5
    for l in range(v+1):
        det = [0]*5
        for j,f in enumerate(factors):
            q = minors(m,t,l,j)
            det = polyadd(det,[c*q for c in f])
        above = polyadd(above,polymul(polymul(a[l],b[v-l]),det))
    return series(above,polymul(den[v],factors[0]))

def audit():
    total = 0
    for m in range(3,33):
        cand = candidates(m)
        scores = {t:triple_score(E) for t,E in cand.items()}
        for D in range(-6,7):
            lead = {t:2*D*w+f for t,(w,f) in scores.items()}
            hits = [t for t,v in lead.items() if v==max(lead.values())]
            if len(hits)<2:
                continue
            baseline = expansion(m,"M",D)
            for t in hits:
                p = expansion(m,t,D)
                delta = tuple(a-b for a,b in zip(p,baseline))
                assert delta[:3] == (0,0,0)
                assert delta[3] == Fraction(3*lead[t],8)
                assert delta[4] == fourth(m,cand[t],D)
                print(f"m={m:2} D={D:2} {t}  third={delta[3]}  fourth={delta[4]}")
                total += 1
    assert total == 12
    for h in range(1,41):
        m = 6*h+2
        a,b = expansion(m,"S",-h),expansion(m,"M",-h)
        assert a[:4] == b[:4]
        assert a[4]-b[4] == Fraction(comb(m,2)*3*h*(6*h-97),32)
        if h in [5,16,17]:
            print(f"m={m:3} D={-h:3} S minus M, fourth={a[4]-b[4]}")
    print("All six leading ties and 40 star-matching comparisons verified.")

if __name__ == "__main__":
    audit()
