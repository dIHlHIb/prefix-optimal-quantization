"""Independent exact search over complete cut sequences, with no optimization DP."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from pathlib import Path


def evaluate(p, w, m):
    # Represent an infinite suffix by a single atom at its mean, plus
    # its within-suffix distortion. No truncation of the measure.
    l = len(p)
    n = l + m
    wt = p + tuple(w / 2**j for j in range(3*n + 1))

    @cache
    def cell(start, stop):
        atoms = [(i, wt[i]) for i in range(start, stop)]
        center = sum(i * a for i, a in atoms) / sum(a for _, a in atoms)
        return sum(a * (i - center)**2 for i, a in atoms)

    # Last cell always starts beyond the prefix since n-1 > l.
    # A finite block entirely in the tail never needs length >3.
    # The cost on just four sites exceeds that of a pair and
    # the infinite remainder for that suffix (97/60 > 4/3).
    # A crossing block with three tail points already exceeds D.
    best = F(16, 3) * w / 2**m  # feasible by singletons, pair, remainder
    winners = []

    def visit(cuts, start, cost):
        nonlocal best
        if len(cuts) == n-1:
            value = cost + 4 * wt[start]
            if value < best:
                best = value
                winners.clear()
            if value == best:
                winners.append(cuts)
            return
        limit = l+2 if start < l else start+3
        for end in range(start+1, limit+1):
            paid = cost + cell(start, end)
            if paid < best:  # infinite remainder costs strictly more than zero
                visit(cuts+(end,), end, paid)

    visit((), 0, F(0))
    assert winners
    isolated = sum(c[l-1] == l for c in winners)
    H = min(a*b/(a+b) for a, b in zip(p, p[1:]+(w,)))
    threshold = F(8, 3) * w / 2**m
    assert (isolated == len(winners)) == (H > threshold)
    assert (isolated > 0) == (H >= threshold)
    if isolated:
        assert best == 2 * threshold and isolated == 2
    return best, len(winners), isolated, H == threshold


def cases():
    for l in range(1, 6):
        yield from permutations(2**j for j in range(1, l+1))
    for l in range(1, 4):
        yield from product([F(2)**i for i in range(-3, 2)], repeat=l)


def audit():
    rows = (Path(__file__).resolve().parents[1] / 'data' / 'dp.txt').read_text().splitlines()
    i = ties = 0
    for p in cases():
        for m in range(3, 6):
            v, count, good, equal = evaluate(tuple(map(F, p)), F(1), m)
            assert rows[i] == f"{p} {m} {v} {count} {good}"
            ties += equal
            i += 1
    assert i == len(rows) == 924 and ties == 47
    print("Verified all", i, "rows including", ties, "threshold ties.")
    # A boundary price of w/3 occurs at p=w/2. Test an internal
    # tie at p=q=2w/3 as well, and a case where both prices tie.
    for ratios in [(F(49,100),), (F(1,2),), (F(51,100),),
                   (F(2,3), F(2,3)), (F(1), F(1,2))]:
        w = F(7,5)
        v, count, good, _ = evaluate(tuple(w*r for r in ratios), w, 3)
        print("prefix/tail", *map(str, ratios), "cost", v, "optima", count, "isolated", good)


if __name__ == "__main__":
    audit()
