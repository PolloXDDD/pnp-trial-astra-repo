"""Checks for reciprocal maps. The finite computations do not assume the asymptotic formula."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal, localcontext

def integer_label(b,t):
    a = t.denominator
    c = 4*t.numerator
    j = isqrt(a//c)
    if c*j*j < a: j += 1
    v = b/t
    sign = 1 if t < F(3,16) else -1
    h = sign*((sign*v)//j)
    return j,h

def check_inverse(b, gaps=1200):
    count, max_weight, max_point = 0,F(0),F(0)
    for i in range(gaps+1):
        u = F(1,4) + F(3*i,4*gaps)
        vp = b/u
        weight=F(0)
        # Test the first 32 values of j with a wider label window than the proof needs.
        for j in range(2,34):
            candidates=0
            w0=j*vp
            for h in range(int(w0)-3,int(w0)+4):
                if h<=0: continue
                t=F(b*b,h*h)/u
                if t>=F(1,4): continue
                if integer_label(b,t)!=(j,h):continue
                count+=1
                candidates+=1
                weight+=t/u
                if t<F(3,16):
                    assert w0<=h<w0+1
                else:
                    assert j==2 and w0-2<h<=w0
            assert candidates<=(3 if j==2 else 1)
        assert weight<F(4,5)
        if weight>max_weight:
            max_weight,max_point=weight,u
    print('b',b,'sampled edges',count,'largest truncated inverse density',float(max_weight),'at u',max_point)

def averaged_coefficient(b,terms=50000):
    # Integrate squared distance exactly on each half unit-cell.
    # Outside the truncation bound the periodic factor by 1/4.
    with localcontext() as ctx:
        ctx.prec=40
        b=Decimal(b)
        def prim(v,n):
            return -1/v + n/v**2 - n*n/(3*v**3)
        lo=Decimal(0)
        for k in range(int(4*b),int(4*b)+terms):
            x = Decimal(k)
            mid = x + Decimal('0.5')
            lo += prim(mid,x)-prim(x,x)
            lo += prim(x+1,x+1)-prim(mid,x+1)
        lo *= b**3/2
        hi=lo+b**3/(24*(4*b+terms)**3)
        print('b',b, 'weighted integral, truncated and with tail bound',round(lo,14),round(hi,14))
        assert abs(lo - Decimal(1)/4608) <= Decimal(1)/(10*b)+(hi-lo)
if __name__=='__main__':
    for b in (32,71,120):
        check_inverse(b)
    for b in (5,10,50,100):
        averaged_coefficient(b)
    print('limiting coefficient', Decimal(1)/4608)
