"""Exact dual inequalities and primal accounting for L=3.

The proof in the manuscript is independent of this calculation. The
congruence test uses all positions, without invoking the density lemma.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import lcm, gcd

slopes = [-F(1,i*i) for i in (1,2,3,4)] + [-F(7,72), F(0)]
constant = [F(1,i) for i in (1,2,3,4)] + [F(1,3), F(0)]
knots = [F(0), F(2,3), F(6,5), F(12,7), F(12,5), F(24,7)]

def g(s):
    j = max(k for k,t in enumerate(knots) if t <= s)
    return constant[j]+slopes[j]*s

def m(s, L=3):
    return max(F(0), *(F(1,i)-s/(i*i) for i in range(1,L+1)))

def test():
    # All choices in the range forced by the private-point bound.
    patterns = set()
    n = 0
    for length in range(1,4):
        for d in combinations_with_replacement(range(1,5), length):
            period = lcm(*d)
            full = set(range(period))
            for r in product(*(range(x) for x in d)):
                n += 1
                sets = [set(range(y,period,x)) for x,y in zip(d,r)]
                if set.union(*sets) != full:
                    continue
                if any(set().union(*(sets[:i]+sets[i+1:])) == full for i in range(length)):
                    continue
                patterns.add(d)
    print(n,'residue specifications. Irredundant induced lists',sorted(patterns))
    assert patterns == {(1,), (2,2), (3,3,3), (2,4,4)}
    # An entry with c >= d can pay for the full cube on its own.
    profiles = {tuple(F(x,c) for x,c in zip(d,cs))
                for d in patterns
                for cs in product(*(tuple(c for c in range(1,max(x,2)) if gcd(c,x)==1)
                                     for x in d))}
    for i,t in enumerate(knots[1:],1):
        assert g(t) == constant[i-1]+slopes[i-1]*t
    assert all(s<=0 for s in slopes)
    endpoint_tests = 0
    for p in profiles:
        test_set = sorted({F(0),F(1)} | {x/d for x in knots for d in p})
        # On each adjacent interval both sides are affine.
        for t in test_set:
            assert sum(g(d*t) for d in p) >= max(0,1-t)
            endpoint_tests += 1
    print(len(profiles),'profiles,',endpoint_tests,'exact dual endpoint tests')
    print('knot       g      homogeneous(3)      homogeneous(4)')
    for t in knots:
        print(t,g(t),m(t),m(t,4))
    sa, sb = knots[3], knots[-1]
    assert sb == 2*sa
    assert F(1,8)*4 == F(1,2)
    # Fraction of target consumed by the extra label = 1/8.
    for t in (sa, knots[4], sb):
        assert m(t/2)==g(t/2)
        assert (1-t/4-m(t/2))/2 == g(t)
    def base(L):
        return F(1,2)+sum(F(1,2*j*j*(j+1)**2) for j in range(1,L))
    def integral(a,b,u,v):  # integral of (a+b*s)/s^3
        return a*(1/u**2-1/v**2)/2 + b*(1/u-1/v)
    value = sum((slopes[i]-slopes[i-1])/(2*t) for i,t in enumerate(knots) if i)
    # Direct primal increment, cutting where the previous line hits zero.
    increment = (integral(F(1,4)-F(1,3),-F(1,16)+F(1,9),sa,F(12,5))
                 + integral(0,-F(7,72)+F(1,9),F(12,5),F(3))
                 + integral(F(1,3),-F(7,72),F(3),sb))
    assert value == base(3)+increment
    assert base(3) < value < base(4)
    print('I3, mixed, I4', base(3), value, base(4))
    print('increase', increment, 'shortfall',base(4)-value)
    print('fraction recovered',increment/(base(4)-base(3)))
    print('signed slope change at 12/5',slopes[4]-slopes[3])
    print('All checks passed.')

if __name__ == '__main__':
    test()
