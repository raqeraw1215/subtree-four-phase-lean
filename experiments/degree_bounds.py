"""Finite part of the fixed-m theorem. Python 3.10+, no dependencies.

Enumerate degree partitions, not graphs. Use only necessary degree tests.
The proof in the paper explains why the upper bound and the equality tests suffice.
The leading term is reported without the common 3/8. Fourth-order tie
breaks are for the actual fractions relative to the matching, without scaling.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, accumulate
from math import comb
from exact import mass, order

def partitions(total, cap, prefix=()):
    """Positive parts in decreasing (weak) order, omitting impossible lengths."""
    if total == 0:
        yield prefix
        return
    for d in range(min(total,cap),0,-1):
        # At most total-d more vertices, and degree < number of vertices.
        if (prefix[0] if prefix else d) >= len(prefix)+1+total-d:
            continue
        yield from partitions(total-d,d,prefix+(d,))

def upper(d):
    """Return W and a rigorous upper bound on C+9T, or None if impossible."""
    p = [0,*accumulate(d)]
    k = len(d)
    for i in range(1,k+1):
        if d[i-1] < i:
            break
        while d[k-1] < i:
            k -= 1
        # Top i degrees: internal directed edges plus crossing edges.
        if p[i] > i*(k-1) + p[-1]-p[k]:
            return None

    # Distinct nonempty threshold sets {v: d(v)>a} for a >= 1.
    # Store set size, degree sum and number of occurrences.
    levels = []
    w = stars = twice = diag = 0
    last = 0
    for u,a in enumerate(d,1):
        if a == 1:
            break
        if u < len(d) and a == d[u]:
            continue
        w += (u-last)*comb(a,2)
        stars += (u-last)*comb(a,3)
        last = u
        mult = a-(d[u] if u < len(d) else 1)
        bound = min(p[u],u*(u-1))
        diag += mult*bound
        twice += mult*mult*bound
        for v,vol,rep in levels:
            twice += 2*mult*rep*min(vol,v*(u-1))
        levels.append((u,p[u],mult))
    return w, stars + twice//2 + 6*(diag//6)

def degrees(E):
    return tuple(sorted(Counter(i for e in E for i in e).values(),reverse=True))

def triple_score(E):
    """Compute (W,C+9T) by actual edge subsets, without degree bounds."""
    w = sum(order(pair)==3 for pair in combinations(E,2))
    f = sum({3:9,4:1}.get(order(triple),0) for triple in combinations(E,3))
    return w,f

def candidates(m):
    r = 2
    while comb(r+1,2) <= m:
        r += 1
    b = m-comb(r,2)
    clique = list(combinations(range(r),2))
    c = {
        "M":[(2*i,2*i+1) for i in range(m)],
        "S":[(0,i+1) for i in range(m)],
        "Q":clique+[(i,r) for i in range(b)],
    }
    if b == 1:
        c["R"] = clique+[(r,r+1)]
    return c

def fourth(m,E,D):
    """Coefficient at n^(-4) in the difference from the m-edge matching."""
    w,_ = triple_score(E)
    alpha = Q(3,4)
    beta = Q(3-D,4)
    s = w*D*(beta+Q(3,2))
    for r in [3,4]:
        def val(v,c):
            g = c*alpha**(v-r)
            return g if r==4 else -g*((v-r)*beta/alpha-Q(comb(v,2),3))
        baseline = val(2*r,2**r)
        s += sum(val(order(B),mass(B))-baseline for B in combinations(E,r))
    return s

def verify(m):
    candidates_m = candidates(m)
    actual = {t:triple_score(E) for t,E in candidates_m.items()}
    deg = {t:degrees(E) for t,E in candidates_m.items()}
    assert all(upper(deg[t]) == actual[t] for t in actual)
    assert len(set(deg.values())) == len(deg)
    # For each W, retain only the largest bound and its equality sequences.
    best, seqs = {}, defaultdict(list)
    count = 0
    for d in partitions(2*m,m):
        data = upper(d)
        if data is None:
            continue
        count += 1
        w,f = data
        assert w <= comb(m,2)
        if f > best.get(w,-1):
            best[w] = f
            seqs[w] = [d]
        elif f == best[w]:
            seqs[w].append(d)
    results = []
    for D in range(-6,7):
        value = max(2*D*w+f for w,f in best.items())
        allowed = {d for w,f in best.items() if 2*D*w+f == value for d in seqs[w]}
        hits = [t for t,(w,f) in actual.items() if 2*D*w+f == value]
        assert hits and allowed == {deg[t] for t in hits},(m,D,allowed,hits)
        if m == 32 and D == -5:
            assert hits == ["M","S"] and value == 0
        if len(hits) > 1:
            c = {t:fourth(m,candidates_m[t],D) for t in hits}
            assert len(set(c.values())) == len(hits)
            print("tie",m,D," ".join(f"{t}={x}" for t,x in c.items()),flush=True)
            results.append(max(c,key=c.get))
        else:
            results.append(hits[0])
    assert results[0] == "M" and results[-1] == ("Q" if m==3 else "S")
    print(f"{m:2} {count:7}     "+"  ".join(results),flush=True)
    return count

if __name__ == "__main__":
    print(" m records   "+" ".join(f"{D:2}" for D in range(-6,7)),flush=True)
    print("Total records:",sum(verify(m) for m in range(3,33)))
