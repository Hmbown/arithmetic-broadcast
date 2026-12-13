"""Finite checks for the arithmetic broadcast note. Python standard library only."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, sqrt


def square():
    # Costs are pairs (a,b) representing a + b sqrt(2).
    sites = [(0,0),(2,0),(2,2),(0,2),(1,1)]  # coordinates doubled
    radii = [(F(1,2),0)]*4 + [(F(-1,2),F(1,2))]
    def add(a,b):
        return tuple(x+y for x,y in zip(a,b))
    def nonnegative(pair):
        a,b = pair
        if b < 0:
            return a >= 0 and a*a >= 2*b*b
        return a >= 0 or a*a <= 2*b*b
    total = (0,0)
    for r in radii:
        assert nonnegative(r)
        total = add(total,r)
    distances = {}
    for i,j in combinations(range(5),2):
        d2 = sum((x-y)**2 for x,y in zip(sites[i],sites[j]))
        dist = {2:(0,F(1,2)),4:(1,0),8:(0,1)}[d2]
        distances[i,j] = dist
        assert nonnegative(tuple(x-y for x,y in zip(dist,add(radii[i],radii[j]))))
    cycle = [0,4,1,2,3,0]
    edges = [tuple(sorted(e)) for e in zip(cycle,cycle[1:])]
    for mask in range(1,16):  # side omitting site 4
        assert sum(((mask>>i)^(mask>>j))&1 for i,j in edges) >= 2
    length = (0,0)
    for e in edges:
        length = add(length,distances[e])
    assert length == add(total,total) == (3,1)
    print(f"Square + center: 15 cuts, 10 dual inequalities, C2=(3+sqrt(2))/2={1.5+sqrt(2)/2:.9f}")


def independent(labels, edges):
    # Exact search for the small diagnostics only.
    for n in range(len(labels),0,-1):
        for sub in combinations(labels,n):
            if all(not e.issubset(sub) for e in edges):
                return sub
    return ()


def clean(d, b, error):
    assert all((x*2**b).denominator == 1 for x in error.values())
    forbidden,edges = set(),set()
    for idx,x in error.items():
        ids = sorted(set(idx))
        if len(ids)==1 and abs(x)>=1:
            forbidden.add(ids[0])
        elif len(ids)>1 and x:
            edges.add(frozenset(ids[:2]))
    sub = independent(sorted(set(range(d))-forbidden),edges)
    eps2 = sum(x*x for x in error.values()) / d
    assert eps2 < 1
    lower = d*(1-eps2)**2/(1-eps2+2*eps2*4**b)
    assert len(sub) >= lower
    return sub,eps2


def normalized_polynomials(z, sub, k):
    # Contract all but leg zero against the same vector, reduce rows mod 2.
    rows = []
    for i in sub:
        diag = z[(i,)*k]
        coeffs = set()
        for tail in product(sub,repeat=k-1):
            c = z[i,*tail]/diag
            assert c.denominator % 2 == 1
            if c.numerator % 2:
                coeffs.symmetric_difference_update([tuple(sorted(tail))])
        rows.append(coeffs)
    return rows


def macaulay_rank(rows, sub, k):
    # Columns are all monomial multiples of the reduced forms at the critical degree.
    degree = len(sub)*(k-2)+1
    index = {m:i for i,m in enumerate(combinations_with_replacement(sub,degree))}
    basis = {}
    for row in rows:
        for m in combinations_with_replacement(sub,degree-(k-1)):
            col = 0
            for term in row:
                col ^= 1 << index[tuple(sorted(m+term))]
            while col:
                j = col.bit_length()-1
                if j not in basis:
                    basis[j] = col
                    break
                col ^= basis[j]
    return len(basis),len(index)


def example():
    k,d,b,q = 5,7,2,3
    error = {(0,)*k:F(1), (1,)*k:F(1,2), (3,)*k:F(-1,4),
             (1,2,2,1,1):F(1,4), (3,4,5,6,3):F(-1,4)}
    sub,eps2 = clean(d,b,error)
    z = {}
    for idx in product(range(d),repeat=k):
        g = (2**q) * (1 + sum(idx))
        z[idx] = F(len(set(idx))==1)-g-error.get(idx,0)
    rows = normalized_polynomials(z,sub,k)
    assert rows == [{(i,)*(k-1)} for i in sub]
    rank,n = macaulay_rank(rows,sub,k)
    assert len(sub)==4 and rank==n
    print(f"Two errors: d={d}, epsilon^2={eps2}, clean labels={sub}, Macaulay rank={rank}/{n}")
    # A collision between two pure powers leaves a common projective zero.
    rows[0] = rows[1]
    bad,_ = macaulay_rank(rows,sub,k)
    assert bad < n
    print(f"Negative control: repeated form, rank={bad}/{n}")


def dense():
    for b in (2,3,4):
        d,k = 2**b,5
        error = {(i,)+(j,)*(k-1):F(1,d) for i,j in product(range(d),repeat=2) if i!=j}
        sub,eps2 = clean(d,b,error)
        assert len(sub)==1 and eps2==F(d-1,d*d)
        print(f"Dense-error control: d={d}, epsilon^2={eps2}, largest clean set={len(sub)}")


def mixed_splits():
    """Check the two-label contraction and its energy estimate across all splits."""
    for k in range(2, 7):
        d, h = 4, k - 1
        x = (1, -2, 3, 0)
        direct = [0]*d
        matrices = [[[0]*d for _ in range(d)] for _ in range(h+1)]
        energy = count = 0
        for idx in product(range(d), repeat=k):
            if len(set(idx)) > 2:
                continue
            i, *tail = idx
            others = [a for a in tail if a != i]
            j, s = (others[0], len(others)) if others else (i, h)
            value = (sum((l+1)*a for l,a in enumerate(idx)) % 11) - 5
            energy += value*value
            count += 1
            term = value
            for a in tail:
                term *= x[a]
            direct[i] += term
            matrices[s][i][j] += value
        assert count == d + comb(d, 2)*(2**k-2)
        grouped = [sum(x[i]**(h-s)*matrices[s][i][j]*x[j]**s
                       for s in range(1,h+1) for j in range(d)) for i in range(d)]
        assert direct == grouped
        weighted = sum(F(v*v, comb(h,s)) for s in range(1,h+1)
                       for row in matrices[s] for v in row)
        assert weighted <= energy
        print(f"Mixed splits: {k} legs, {count} locations, contraction and energy verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks are enabled")
    square()
    example()
    dense()
    mixed_splits()
