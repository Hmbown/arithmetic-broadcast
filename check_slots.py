"""Exact finite example for the laminar slot projectors. Run with python3 -I -S.

Four parties, four labels, t=4 slots, r=1, m=2 (not m=t). Two slots
sharing a line on a cut side are killed by antisymmetrizing that side.
Indeed their span, over all pairs and lines, is the sum of the pairwise
symmetric spaces by polarization. Its orthogonal complement is the
alternating space. We use 4! times its projector to stay over the integers.

This checks one choice of parameters, not the asymptotic norm estimate.
"""
from itertools import combinations, permutations, product
from math import factorial, prod


SLOTS = tuple(range(4))
PARTIES = tuple(range(4))
CUTS = ((0,), (0, 1), (2,))
IDENTITY = (SLOTS,) * len(PARTIES)


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in combinations(SLOTS, 2))


def move(word, cut, p):
    # One slot permutation for each party. Distinct such tuples send the
    # basis vector with labels 0,1,2,3 at each party to distinct vectors.
    return tuple(tuple(row[j] for j in p) if i in cut else row
                 for i, row in enumerate(word))


def alternate(terms, cut):
    result = {}
    for p in permutations(SLOTS):
        s = sign(p)
        for word, coeff in terms.items():
            key = move(word, cut, p)
            result[key] = result.get(key, 0) + s * coeff
    return {w: c for w, c in result.items() if c}


def operator(*cuts):
    terms = {IDENTITY: 1}
    for cut in cuts:
        terms = alternate(terms, cut)
    return terms


def evaluate(witness, tensor):
    # Apply the product to the distinct-label basis vector, then pair
    # with tensor^⊗4. The commuting product is self-adjoint.
    return sum(c * prod(tensor[idx] for idx in zip(*w))
               for w, c in witness.items())


def rank_one(idx, cut, label):
    # Across this cut, an outer product of two dense integer factors.
    # Modulo two it reduces to the single entry (label,...,label).
    def factor(side):
        return int(all(idx[i] == label for i in side)) + 2 * (
            1 + sum((i + 1) * idx[i] for i in side) ** 2)
    return factor(cut) * factor(tuple(i for i in PARTIES if i not in cut))


def half_degree(indices, b, q):
    # Two nested cuts. At most one copy of each cut can survive, so
    # four slots now force at least two perturbations. Expand over Z[u].
    cuts = CUTS[:2]
    witness = operator(*cuts)
    z = {idx: sum(rank_one(idx, cut, i) for i, cut in enumerate(cuts))
         for idx in indices}
    g = {idx: int(idx in ((2,)*4, (3,)*4)) for idx in indices}
    coefficients = [0]*5
    for w, sign_w in witness.items():
        term = [sign_w]
        for idx in zip(*w):
            nxt = [0]*(len(term)+1)
            for power, c in enumerate(term):
                nxt[power] += c*z[idx]
                nxt[power+1] += c*g[idx]
            term = nxt
        coefficients = [a+c for a,c in zip(coefficients,term)]
    assert coefficients[:2] == [0,0] and coefficients[2] % 2 == 1
    u = 1 << (b+q)
    value = evaluate(witness, {idx: z[idx]+u*g[idx] for idx in indices})
    assert value == sum(c*u**j for j,c in enumerate(coefficients))
    assert value % (2*u*u) == u*u
    print(f"Two nested cuts: coefficients {coefficients}, scaled v2={2*(b+q)}")


def main():
    for cut in CUTS:
        assert operator(cut, cut) == {
            w: factorial(len(SLOTS)) * c for w, c in operator(cut).items()}
    for a, b in combinations(CUTS, 2):
        assert operator(a, b) == operator(b, a)
    assert operator((0, 1), (1, 2)) != operator((1, 2), (0, 1))
    print("Scaled idempotence and nested/disjoint commutation verified. Crossing pair fails.")

    witness = operator(*CUTS)
    for cut in CUTS:
        for i, j in combinations(SLOTS, 2):
            swap = list(SLOTS)
            swap[i], swap[j] = j, i
            # Check the sign flip coefficient by coefficient. This kills
            # every word with repeated cut-side vector in these slots.
            assert all(witness[move(w, cut, swap)] == -c for w, c in witness.items())

    diagonal = {idx: int(len(set(idx)) == 1) for idx in product(SLOTS, repeat=4)}
    assert evaluate(witness, diagonal) == 1
    print(f"All 18 cut/pair sign flips pass on {len(witness)} terms. Diagonal value 1.")

    # Z has three summands with different designated rank-one cuts. Four
    # slots force a repeated cut unless at least one slot comes from G.
    b, q = 1, 8
    scaled_z = {idx: sum(rank_one(idx, cut, j) for j, cut in enumerate(CUTS))
                for idx in diagonal}
    assert evaluate(witness, scaled_z) == 0
    scaled_sum = scaled_z.copy()
    scaled_sum[(3,) * 4] += 2 ** (q + b)
    value = evaluate(witness, scaled_sum)
    # P is homogeneous of degree four. Check the exact valuation after
    # undoing the common denominator, without floating-point arithmetic.
    assert value % (2 ** (q + b + 1)) == 2 ** (q + b)
    print(f"P(Z)=0 and v2(P(Z+G))={q - 3*b} at b={b}, q={q} (one forced G slot).")
    half_degree(diagonal, b, q)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks are enabled")
    main()
