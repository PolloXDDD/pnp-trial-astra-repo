"""Generate rational candidate prices for Section 24.

The search uses chain partitions only. The separate checker covers *all*
irredundant lists and does not depend on this search procedure.

python3 -B find_prices.py 4 10 > price-certificates.json
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
import json
import sys


def chains(L, d=1, fixed=()):
    """Split just the current last class, with any remaining budget."""
    yield fixed + (d,)
    for j in range(2, L + 1):
        yield from chains(L - j + 1, j*d, fixed + (j*d,) * (j-1))


def search(L):
    patterns = []
    for p in chains(L):
        d, m = max(p), p.count(max(p))
        aux = tuple((Q(e, d), n) for e, n in Counter(p).items() if e < d)
        weight = sum(n*r*r for r, n in aux) / Q(m)
        patterns.append((d, m, aux, p, weight))

    # On each sweep interval the affine continuation is valid until a
    # smaller argument reaches a knot or a competing line overtakes it.
    D = Q(2**(L - 1))
    knots, forms, selected = [Q(0)], [], []
    s = Q(0)
    while s < D:
        lines = [(Q(0), Q(0), (), Q(0))]
        end = D
        for d, m, aux, p, weight in patterns:
            a, b = Q(1), Q(-1, d)
            for ratio, multiplicity in aux:
                j = bisect_right(knots, ratio*s) - 1
                u, v = forms[j] if forms else (Q(1), Q(-1))
                if j+1 < len(knots):
                    end = min(end, knots[j+1] / ratio)
                a -= multiplicity*u
                b -= multiplicity*ratio*v
            lines.append((a/m, b/m, p, weight))
        a, b, p, _ = max(lines, key=lambda z: (z[0] + z[1]*s, z[1], -z[3], z[2]))
        for u, v, _, _ in lines:
            if v > b:
                end = min(end, (a-u)/(v-b))
        if not forms or forms[-1] != (a, b):
            if forms:
                assert a + b*s == forms[-1][0] + forms[-1][1]*s
                knots.append(s)
            forms.append((a, b))
        if not selected or selected[-1][1] != p:
            selected.append((s, p))
        assert end > s
        s = end
    if forms[-1] != (0, 0):
        assert forms[-1][0] + forms[-1][1]*D == 0
        knots.append(D)
        forms.append((Q(0), Q(0)))
    if selected[-1][1]:
        selected.append((D, ()))
    return dict(nodes=[(s, a+b*s) for s, (a, b) in zip(knots, forms)], active=selected)


if __name__ == "__main__":
    low, high = map(int, sys.argv[1:3])
    out = {}
    for cap in range(low, high + 1):
        out[cap] = search(cap)
        print("Found candidate", cap, file=sys.stderr, flush=True)
    print(json.dumps(out, default=str, separators=(",", ":")))
