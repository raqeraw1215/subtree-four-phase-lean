"""Pure Python, arbitrary-precision integers. Run from any directory with Python >=3.10."""
from collections import Counter
from itertools import combinations, permutations
from math import comb, prod
import argparse

# The order of these lists is immaterial. Labels begin at 0 and omit no support vertex.
templates = {
    "star":   "01 02 03 04",
    "paw":    "01 02 12 03",
    "triE":   "01 02 12 34",
    "match":  "01 23 45 67",
    "cycle":  "01 12 23 03",
    "path":   "01 12 23 34",
    "fork":   "01 02 03 34",
    "clawE":  "01 02 03 45",
    "pathE":  "01 12 23 45",
    "twoP3":  "01 12 34 45",
    "wedge2": "01 12 34 56",
}
graphs = {key: tuple(tuple(map(int, edge)) for edge in row.split())
          for key, row in templates.items()}

def order(edges):
    return len(set().union(*edges))

def relabel(edges, p):
    return tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in edges))

def orbits():
    """Exhibit the eleven disjoint orbits, with actual labels, inside K_8."""
    all_edges = set(combinations(combinations(range(8), 2), 4))
    seen = set()
    for tag, edges in graphs.items():
        orbit = {relabel(edges, p) for p in permutations(range(8), order(edges))}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        print(f"{tag:6}  support {order(edges)}  orbit {len(orbit):4}  "
              f"aut on support {fall(8,order(edges))//len(orbit):2}")
    assert seen == all_edges and len(seen) == comb(28, 4)
    print("Exhausted all", len(seen), "four-edge sets in K_8.")

def mass(edges):
    """Return zero for a cyclic subset, else the product of component orders."""
    blocks = []
    for x, y in edges:
        touched = [c for c in blocks if x in c or y in c]
        if any(x in c and y in c for c in touched):
            return 0
        blocks = [c for c in blocks if c not in touched] + [set([x, y]).union(*touched)]
    return prod(map(len, blocks))

def profile(edges):
    ans = Counter()
    for r in range(0, len(edges)+1):
        for b in combinations(edges, r):
            ans[r, order(b)] += (-1)**r * mass(b)
    return {t: c for t, c in ans.items() if c}

profiles = {name: profile(e) for name, e in graphs.items()}
keys = sorted({t for p in profiles.values() for t in p if t[0] >= 2})
basis = {name: tuple(p.get(t, 0) for t in keys) for name, p in profiles.items()}

def fall(n, k):
    return prod(range(n-k+1, n+1))

def scores(n, k):
    # Powers including k^(k-2) cancel from all comparisons.
    # Evaluate each of the nine possible terms only once per pair.
    u = [k**(4-r)*fall(k-3, v-3)*fall(n-v, 8-v) for r, v in keys]
    return {a: sum(map(int.__mul__, u, row)) for a, row in basis.items()}

def counts(n, k):
    # Also works for n < 8, provided the given graph fits.
    d = k**4
    out = {}
    for a, p in profiles.items():
        if order(graphs[a]) > n:
            continue
        terms = sum(c * comb(n-v, k-v)*k**(4-r) for (r, v), c in p.items() if v <= k)
        out[a], rest = divmod(terms*k**(k-2), d)
        assert not rest
    return out

def determinant(a):
    """Bareiss elimination on a positive semidefinite Laplacian minor."""
    den = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        if not pivot:
            return 0
        for j in range(i+1, len(a)):
            for l in range(i+1, len(a)):
                a[j][l], rem = divmod(pivot*a[j][l] - a[j][i]*a[i][l], den)
                assert not rem
        den = pivot
    return a[-1][-1]

def matrix_count(n, k, edges):
    """Sum independent Matrix-Tree counts over k-sets, grouping unused labels."""
    v = order(edges)
    total = 0
    for r in range(max(0, v+k-n), min(v, k)+1):
        for chosen in combinations(range(v), r):
            a = [[k-1 if i == j else -1 for i in range(k)] for j in range(k)]
            for u, w in edges:
                if u in chosen and w in chosen:
                    i, j = chosen.index(u), chosen.index(w)
                    a[i][i] -= 1
                    a[j][j] -= 1
                    a[i][j] = a[j][i] = 0
            total += comb(n-v, k-r)*determinant([row[:-1] for row in a[:-1]])
    return total

def prediction(n, k):
    d = 3*(n+1)-4*k
    return "star" if d >= 4 else "paw" if d >= 0 else "triE" if d == -1 else "match"

def winners(data):
    top = max(data.values())
    return tuple(a for a in data if data[a] == top)

def small(bound):
    checks = 0
    for n in range(4, bound+1):
        for k in range(3, n+1):
            data = counts(n, k)
            for name, value in data.items():
                assert value == matrix_count(n, k, graphs[name]), (n,k,name)
                checks += 1
            if n >= 8:
                s = scores(n, k)
                for name, value in data.items():
                    assert ((value-data["match"])*fall(n,8)*k**4 ==
                            (s[name]-s["match"])*fall(k,3)*comb(n,k)*k**(k-2))
            if n < 8 or winners(data) != (prediction(n,k),):
                print(f"n={n:2}, k={k:2}, D={3*(n+1)-4*k:3}, "
                      f"winners={','.join(winners(data))}, max={max(data.values())}, "
                      f"predicted={prediction(n,k)} ({data.get(prediction(n,k),'infeasible')})")
    print(f"Matrix-Tree cross-checks through n={bound}: {checks}")

def sweep(bound):
    histogram = Counter()
    failures = []
    for n in range(8, bound+1):
        for k in range(3, n+1):
            won = winners(scores(n, k))
            histogram[won] += 1
            if won != (prediction(n, k),):
                failures.append((n, k, won))
    print(f"8 <= n <= {bound}, 3 <= k <= n. Pairs: {histogram.total()}")
    print("By winner:", dict(histogram))
    print("Exceptions:", failures)
    assert histogram.total() == (bound-2)*(bound-1)//2-15
    if bound == 1000:
        assert histogram.total() == 498486
    assert all(n in (8,12,16) for n,k,won in failures)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--bound", type=int, default=1000)
    ap.add_argument("--cross-check", type=int, default=17)
    args = ap.parse_args()
    orbits()
    print("Signed forest weights:", keys)
    for name, row in basis.items():
        print(f"{name:6}  {row}")
    small(args.cross_check)
    sweep(args.bound)
