"""Rational finite LP of Theorem 23.3. No floating-point solver is needed.

python3 -B price_grid.py --export L N  emits an exact sparse JSON instance.
Columns start at zero. Minimize offset + objective dot values under bounds
and rows of the form (column -> coefficient) dot values >= rhs. All
fractions are string-encoded. The direct residue enumeration is intended
for small caps. The error bound applies to the exact optimum, not to the
value of an arbitrary feasible vector or a numerical solver's estimate.
"""
from bisect import bisect_left
import json
import sys
from cover_prices import Q, B, linear_integral, small_profiles, price


def program(L, N, extra=()):
    if L < 1 or N < 4:
        raise ValueError("Expected L >= 1 and N >= 4")
    D, alpha = Q(2**(L-1)), Q(1, 2**L)
    grid = {alpha, Q(1), D, *(Q(s) for s in extra if alpha <= s <= D)}
    a = alpha
    while a < D:
        a = min(D, a * Q(N+1, N))
        grid.add(a)
    grid = sorted(grid)
    objective = [Q(0)] * len(grid)
    for i, (a, b) in enumerate(zip(grid, grid[1:])):
        assert b-a <= a/N
        objective[i] += linear_integral(a, b, b/(b-a), -1/(b-a))
        objective[i+1] += linear_integral(a, b, -a/(b-a), 1/(b-a))
    offset = Q(1, 2) - linear_integral(alpha, Q(1), Q(1), Q(-1))
    rows = []
    for P in sorted(set(small_profiles(L))):
        knots = {alpha, Q(1)} | {s/e for e in P for s in grid if alpha <= s/e <= 1}
        for t in sorted(knots):
            row = {}
            for e in P:
                s = e*t
                j = bisect_left(grid, s)
                if grid[j] == s:
                    row[j] = row.get(j, 0) + Q(1)
                else:
                    w = (s-grid[j-1])/(grid[j]-grid[j-1])
                    row[j-1] = row.get(j-1, 0) + 1-w
                    row[j] = row.get(j, 0) + w
            assert sum(row.values()) == len(P)
            rows.append((row, 1-t))
    return dict(grid=grid, offset=offset, objective=objective,
                bounds=[(B(s), Q(2)) for s in grid], rows=rows,
                error=(Q(1, 6)+2/alpha**2)/N)


def check():
    for L, nodes, expected in [
        (1, [(0, 1), (1, 0)], Q(1, 2)),
        (2, [(0, 1), (Q(2, 3), Q(1, 3)), (2, 0)], Q(5, 8)),
        (3, [(0, 1), (Q(2, 3), Q(1, 3)), (Q(6, 5), Q(1, 5)),
             (Q(12, 7), Q(1, 7)), (Q(12, 5), Q(1, 10)), (Q(24, 7), 0)], Q(739, 1152))
    ]:
        nodes = [(Q(a), Q(b)) for a, b in nodes]
        data = program(L, 8, [s for s, _ in nodes])
        vals = [price(nodes, s) for s in data["grid"]]
        assert all(a <= v <= b for (a, b), v in zip(data["bounds"], vals))
        for row, rhs in data["rows"]:
            assert sum(c * vals[j] for j, c in row.items()) >= rhs
        value = data["offset"] + sum(a*b for a, b in zip(data["objective"], vals))
        assert value == expected
        print("L", L, "grid nodes", len(vals), "rows", len(data["rows"]),
              "known feasible price", value)


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--export":
        print(json.dumps(program(int(sys.argv[2]), int(sys.argv[3])), default=str))
    elif len(sys.argv) == 1:
        check()
    else:
        raise SystemExit("Usage: python3 -B price_grid.py [--export L N]")
