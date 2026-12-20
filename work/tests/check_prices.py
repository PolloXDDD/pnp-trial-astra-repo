"""Exact verifier for Section 24. The candidate generator is not imported.

Run python3 -B check_prices.py [--direct] [L ...] in a clean source checkout.
All inequalities use integers and fractions. Coordinates in the JSON
file are strings parsed as fractions. No third-party modules are needed.
"""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import lcm
from pathlib import Path
import json
import sys

from cover_prices import B, cost, lines, realizes


@cache
def weight(n):
    """Sum (p-1) over prime factors with multiplicity."""
    if n == 1:
        return 0
    for p in range(2, n+1):
        if n % p == 0:
            return p-1 + weight(n//p)
    raise ValueError(n)


def candidates(r, n, divisors):
    """All sorted lists surviving the digit and density bounds.

    For each proper divisor a of n, at most r-1-weight(n)+weight(a)
    entries may divide a. During recursion left[a] is the unused budget.
    """
    proper = [1] + [a for a in divisors if a < n]
    left = {a: r-1-weight(n)+weight(a) for a in proper}
    uses = {d: [a for a in proper if a % d == 0] for d in divisors}
    sizes = {d: n//d for d in divisors}

    def visit(j, remaining, need, sofar):
        if remaining == 0:
            if need <= 0 and lcm(*sofar) == n:
                yield sofar
            return
        for k in range(j, len(divisors)):
            d = divisors[k]
            if remaining*sizes[d] < need:
                break
            if any(left[a] == 0 for a in uses[d]):
                continue
            # With other classes present, d copies of d would either
            # repeat a class or cover the entire group on their own.
            if r > d and len(sofar) >= d-1 and sofar[1-d] == d:
                continue
            for a in uses[d]:
                left[a] -= 1
            yield from visit(k, remaining-1, need-sizes[d], sofar+(d,))
            for a in uses[d]:
                left[a] += 1

    assert weight(n) < r
    yield from visit(0, r, n, ())



@cache
def possible_on_fibers(p):
    """Necessary test. Relax any consistency between distinct fibers.

    Each class whose modulus is divisible by the prime q belongs to one
    q-residue and there has modulus d/q. All other classes occur in each
    fiber with unchanged modulus. Enumerate distributions up to a
    permutation of the fibers. Subcovers need not be irredundant.
    """
    if not p or sum(Q(1, d) for d in p) < 1:
        return False
    if p[0] == 1:
        return True
    q = next(j for j in range(2, p[0]+1) if p[0] % j == 0)
    shared = tuple(e for e in p if e % q)
    split = tuple(e//q for e in p if e % q == 0)

    def distribute(i, bins):
        if i == len(split):
            return all(possible_on_fibers(tuple(sorted(shared + group))) for group in bins)
        seen = set()
        for j, group in enumerate(bins):
            if group in seen:
                continue
            seen.add(group)
            new_bin = group + (split[i],)
            if distribute(i + 1, bins[:j]+[new_bin]+bins[j+1:]):
                return True
        return False
    return distribute(0, [()] * q)


class Price:
    def __init__(self, data):
        self.nodes = [(Q(s), Q(g)) for s, g in data["nodes"]]
        self.knots = [s for s, _ in self.nodes]
        assert self.knots == sorted(set(self.knots))
        assert self.nodes[0] == (0, 1) and self.nodes[-1][1] == 0
        assert all(y >= B(s) for s, y in self.nodes)
        self.form = [(u, v) for _, _, u, v in lines(self.nodes)] + [(Q(0), Q(0))]
        assert self.form[0] == (1, -1)

    def __call__(self, s):
        assert s >= 0
        u, v = self.form[bisect_right(self.knots, s) - 1]
        return u + v*s

    def denominators(self, D):
        # On each subinterval g(s/c)-g(s) is affine, then identically zero.
        for c in range(2, D):
            for s in self.knots:
                assert self(s/c) >= self(s) and self(s) >= self(c*s), (c, s)

    def tests(self, divisors, cap):
        """Pack all exact endpoint tests into independent integer fields.

        For a row with denominator m write V[d]=m*g(d*t), R=m*(1-t).
        Its field starts with H-R for a power H exceeding both R and
        cap*max(V). Adding the selected V's sets bit H iff the row passes.
        The result is < 2H so a carry never crosses a field boundary.
        """
        times = {s/d for s in self.knots for d in divisors if 0 < s < d}
        values = {d: 0 for d in divisors}
        mask = bias = width = tests = 0
        for t in sorted(times):
            prices = {d: self(d*t) for d in divisors}
            if all(d*v >= 1-t for d, v in prices.items()):
                continue  # follows from sum 1/d >= 1
            m = lcm(t.denominator, *(v.denominator for v in prices.values()))
            row = {d: int(m*v) for d, v in prices.items()}
            rhs = int(m*(1-t))
            high = 1 << max(rhs, cap*max(row.values())).bit_length()
            mask += high << width
            bias += (high-rhs) << width
            for d in divisors:
                values[d] += row[d] << width
            width += high.bit_length()
            tests += 1
        return mask, bias, values, tests

    def all_covers(self, L, direct):
        """No monotonicity or assertion that a cover partitions is used."""
        D = 2**(L-1)
        self.denominators(D)
        total = exceptional = comparisons = 0
        for n in range(2, D+1):
            if weight(n) >= L:
                continue
            divs = [d for d in range(2, n+1) if n % d == 0]
            mask, bias, values, tests = self.tests(divs, L)
            for r in range(weight(n)+1, L+1):
                for p in candidates(r, n, divs):
                    total += 1
                    comparisons += tests
                    if (sum(map(values.__getitem__, p), bias) & mask) != mask:
                        # A possible violation must be ruled out by residues.
                        exceptional += 1
                        if direct or possible_on_fibers(p):
                            assert not realizes(p), ("unpaid cover", L, n, p)
        return total, exceptional, comparisons

    def witnesses(self, L, data):
        active = [(Q(s), tuple(ds)) for s, ds in data["active"]]
        assert active[0] == (0, (1,))
        assert active[-1] == (self.knots[-1], ())
        events = defaultdict(Q)
        for (a, ds), (b, _) in zip(active, active[1:]):
            assert a < b and len(ds) <= L
            if not ds:
                # An internal gap in the positive set is allowed.
                assert self(a) == self(b) == 0
                assert all(y == 0 for s, y in self.nodes if a < s < b)
                continue
            assert all(type(d) is int and d >= 1 for d in ds)
            assert all(f % e == 0 for e, f in zip(ds, ds[1:]))
            assert sum(Q(1, d) for d in ds) == 1  # nested partition
            d = max(ds)
            m = ds.count(d)
            assert b <= d
            cuts = {a, b} | {s*d/e for s in self.knots for e in ds if a < s*d/e < b}
            for s in cuts:
                assert sum(self(s*e/d) for e in ds) == 1-s/d, (s, ds)
            for e in ds:
                if e != d:
                    events[a*e/d] += Q(e*e, d*d*m)
                    events[b*e/d] -= Q(e*e, d*d*m)
        load = peak = Q(0)
        for s, change in sorted(events.items()):
            load += change
            assert 0 <= load < 1, (L, s, load)
            peak = max(peak, load)
        assert load == 0
        return len(active)-1, peak

def verify(L, data, direct=False):
    g = Price(data)
    pieces, peak = g.witnesses(L, data)
    total, exceptional, tests = g.all_covers(L, direct)
    value = cost(g.nodes)
    by_slopes = sum((g.form[j][1]-g.form[j-1][1])/(2*s)
                    for j, s in enumerate(g.knots) if j)
    assert value == by_slopes
    rises = [(s, g.knots[j+1], v) for j, (s, (_, v)) in
             enumerate(zip(g.knots, g.form)) if v > 0]
    assert bool(rises) == (L >= 7)
    zeros = [s for s, y in g.nodes[:-1] if y == 0]
    if L < 10:
        assert not zeros
    elif L == 10:
        assert zeros == [Q(65880, 301), Q(774144, 3457)]
        assert g((zeros[0]+zeros[1])/2) == 0
        assert g.knots[-1] == Q(37440, 131) and g(Q(256)) == Q(1, 1024)
    print("L", L, "nodes", len(g.nodes), "active intervals", pieces,
          "peak", peak, "positive slopes", len(rises))
    print("  candidate lists", total, "rejected by residues", exceptional,
          "integer comparisons", tests)
    print("  exact cost", value, flush=True)
    if zeros:
        print("  internal zero nodes", *zeros, flush=True)
    if L == 7:
        a, b, slope = rises[0]
        assert (a, b, slope) == (Q(171360, 7993), Q(240, 11), Q(1, 1920))
        assert g(a) == slope*a and g(b) == slope*b
        assert peak == Q(59, 432)
        for e, d in [(2, 2), (4, 4), (12, 10), (24, 20)]:
            cuts = {a, b} | {s*48/e for s in g.knots if a < s*48/e < b}
            for s in cuts:
                assert g(s*e/48) == Q(1, d) - s*e/(48*d*d)
        lower = (1-peak)/(1+peak)*slope*(b-a)**2/(4*b**3)
        assert lower == Q(79274063, 57819399891148800) > Q(1, 10**9)
        print("  monotone price loss at least", lower, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = json.loads(Path(__file__).with_name("price-certificates.json").read_text())
    direct = "--direct" in sys.argv
    caps = [int(s) for s in sys.argv[1:] if s != "--direct"] or sorted(map(int, data))
    for L in caps:
        verify(L, data[str(L)], direct)
