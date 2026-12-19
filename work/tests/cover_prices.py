"""Exact price and step-packing certificates for research draft 19.

Only Python's standard library is required. All breakpoints are rational.
Run this file with assertions enabled. A price consists of (start, value)
pairs, linearly interpolated up to the last node and zero afterwards.
An allocation row (P, left, right, x) uses x_P(t)=x on the open interval.
Different rows add, even if some entries in a profile coincide.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, lcm


def lines(nodes):
    for (a, v), (b, w) in zip(nodes, nodes[1:]):
        slope = (w - v) / (b - a)
        yield a, b, v - a * slope, slope


def price(nodes, s):
    assert s >= 0
    if s >= nodes[-1][0]:
        return Q(0)
    for a, b, u, v in lines(nodes):
        if a <= s <= b:
            return u + v * s
    raise ValueError(s)


def linear_integral(a, b, u, v):
    """Integral of (u+v*s)/s^3."""
    assert 0 < a < b
    return u * (1 / a**2 - 1 / b**2) / 2 + v * (1 / a - 1 / b)


def cost(nodes):
    assert nodes[0] == (0, 1) and nodes[-1][1] == 0
    ans = Q(0)
    for a, b, u, v in lines(nodes):
        assert a < b
        if a == 0:
            assert u == 1 and v == -1
        else:
            ans += linear_integral(a, b, u - 1, v + 1)
    b = nodes[-1][0]
    return ans + 1 / b - 1 / (2 * b**2)


def B(s):
    return max(Q(0), 1 - s)


def feasible_price(nodes, profiles):
    assert all(isinstance(x, Q) and isinstance(y, Q) for x, y in nodes)
    assert nodes[0] == (0, 1) and nodes[-1][1] == 0
    assert all(y >= B(x) for x, y in nodes)
    tests = 0
    for P in profiles:
        points = {Q(0), Q(1)} | {s / e for s, _ in nodes for e in P if s <= e}
        for t in points:
            left = sum(price(nodes, e * t) for e in P)
            assert left >= B(t), (P, t, left, B(t))
            tests += 1
    return tests


def feasible_packing(L, allowed, rows):
    alpha = Q(1, 2**L)
    events = {}
    value = Q(0)
    for P, a, b, x in rows:
        assert P in allowed and alpha <= a < b <= 1 and x >= 0
        assert all(isinstance(q, Q) for q in (*P, a, b, x))
        for e in P:
            events[a * e] = events.get(a * e, 0) + e**2 * x
            events[b * e] = events.get(b * e, 0) - e**2 * x
        # Integrate c_P directly, without evaluating the proposed price.
        cuts = sorted({a, b} | {1 / e for e in P if a < 1 / e < b})
        for lo, hi in zip(cuts, cuts[1:]):
            active = [e for e in P if e * lo < 1]
            value += x * linear_integral(lo, hi, 1 - len(active), sum(active) - 1)
    load = Q(0)
    for s, delta in sorted(events.items()):
        load += delta
        assert 0 <= load <= 1, (s, load)
    assert load == 0
    return value + Q(1, 2), len(events)


def realizes(d):
    """Exact residue search. Branch on the class covering the first gap.

    A chosen class must keep some private point throughout. Every final
    irredundant cover can be visited by some ordering of its classes.
    """
    period = lcm(*d)
    full = (1 << period) - 1
    masks = {e: full // ((1 << e) - 1) for e in set(d)}

    def extend(left, uncovered, private):
        if not uncovered:
            return not left
        if not left or uncovered.bit_count() > sum(period // e for e in left):
            return False
        first = (uncovered & -uncovered).bit_length() - 1
        for j, e in enumerate(left):
            if j and left[j - 1] == e:
                continue
            block = masks[e] << (first % e)
            kept = tuple(p & ~block for p in private)
            if all(kept) and extend(left[:j] + left[j+1:], uncovered & ~block,
                                    kept + (uncovered & block,)):
                return True
        return False
    return extend(d, full, ())


def small_profiles(L):
    """Direct enumeration for small L, with no monotonicity shortcut."""
    for r in range(2, L+1):
        for d in combinations_with_replacement(range(2, 2**(r-1)+1), r):
            if sum(Q(1, e) for e in d) < 1 or not realizes(d):
                continue
            factors = [[Q(e, c) for c in range(1, e) if gcd(e, c) == 1] for e in d]
            yield from product(*factors)


def check_three():
    nodes = [(Q(0), Q(1)), (Q(2, 3), Q(1, 3)), (Q(6, 5), Q(1, 5)),
             (Q(12, 7), Q(1, 7)), (Q(12, 5), Q(1, 10)), (Q(24, 7), Q(0))]
    rows = [
        ((Q(2),) * 2, Q(1, 3), Q(3, 7), Q(1, 8)),
        ((Q(2),) * 2, Q(3, 7), Q(3, 5), Q(7, 64)),
        ((Q(3),) * 3, Q(2, 5), Q(4, 7), Q(7, 216)),
        ((Q(2), Q(4), Q(4)), Q(3, 7), Q(6, 7), Q(1, 32)),
    ]
    profiles = set(small_profiles(3))
    dual = cost(nodes)
    endpoints = feasible_price(nodes, profiles)
    primal, events = feasible_packing(3, profiles, rows)
    assert dual == primal == Q(739, 1152)
    print("Reduced ordered profiles", len(profiles), "dual endpoint checks", endpoints)
    print("Allocation pieces", len(rows), "distinct load events", events)
    print("Price", dual, "packing including baseline", primal, "gap", dual - primal)


if __name__ == "__main__":
    check_three()
