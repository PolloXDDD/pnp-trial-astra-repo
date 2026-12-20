"""Build explicit primal witnesses from the active intervals in draft 20.

Independently integrates the original packing objective from Section 23.
The checker for the dual and the stability theorem are not imported.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import sys
from cover_prices import cost, feasible_packing


def packing(L, data):
    nodes = [(Q(s), Q(v)) for s, v in data["nodes"]]
    active = [(Q(s), tuple(q)) for s, q in data["active"]]
    assert active[0] == (0, (1,)) and active[-1][1] == ()
    # Each secondary ratio is a reciprocal integer. Include the iterated
    # images of every endpoint. No active interval straddles one of them.
    start = active[1][0]
    cuts = sorted({s/j for s, _ in active for j in range(1, int(s/start)+1)})
    incoming = [Q(0)] * len(cuts)
    rows = []
    allowed = set()
    for (a, ds), (b, _) in reversed(list(zip(active[1:], active[2:]))):
        if not ds:
            continue
        assert 2 <= len(ds) <= L and all(e >= 2 for e in ds)
        assert all(f % e == 0 for e, f in zip(ds, ds[1:]))
        assert sum(Q(1, e) for e in ds) == 1
        P = tuple(map(Q, ds))
        allowed.add(P)
        d = max(ds)
        m = ds.count(d)
        secondary = Counter(e for e in ds if e < d)
        for j in reversed(range(bisect_left(cuts, a), bisect_left(cuts, b))):
            u, v = cuts[j:j+2]
            # Use exactly the remaining capacity at the largest argument.
            x = (1 - incoming[j]) / (d*d*m)
            assert x > 0
            rows.append((P, u/d, v/d, x))
            for e, n in secondary.items():
                lo, hi = u*e/d, v*e/d
                assert hi <= u
                if hi <= start:
                    continue
                l, r = bisect_left(cuts, lo), bisect_left(cuts, hi)
                assert cuts[l] == max(lo, start) and cuts[r] == hi
                for i in range(l, r):
                    incoming[i] += e*e*n*x
    value, count = feasible_packing(L, allowed, rows)
    assert value == cost(nodes)
    print("L", L, "primal rows", len(rows), "events", count, "zero gap at", value, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = json.loads(Path(__file__).with_name("price-certificates.json").read_text())
    for L in list(map(int, sys.argv[1:])) or sorted(map(int, data)):
        packing(L, data[str(L)])
