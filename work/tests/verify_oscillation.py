"""Integer and rational bounds on the constants C_0 and W(0) in the manuscript.
No floating point operation is used in a test. All logs are natural.
"""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal, localcontext

N = 20000
S = 10**24

def floor_scaled(r):
    return (r.numerator*S)//r.denominator

def log2range(n,d):
    """Enclose S log(n/d), 1 <= n/d <= 2, using the atanh series."""
    assert 0<d<=n<=2*d
    # Only the recurrence for odd powers is rounded.
    a,b=n-d,n+d
    lo,hi=S*a//b,(S*a+b-1)//b
    L=H=0
    for i in range(28):
        j = 2*i+1
        L += 2*lo//j
        H += (2*hi+j-1)//j
        lo = lo*a*a//(b*b)
        hi = (hi*a*a+b*b-1)//(b*b)
    # Remaining series bounded by 2*hi/(57*(1-1/9)).
    return L,H+(18*hi+8*57-1)//(8*57)

L2,H2=log2range(2,1)

def log_interval(n,d=1):
    assert n>=d>0
    k=n.bit_length()-d.bit_length()
    if n<d*(1<<k):
        k-=1
    u,v=log2range(n,d*(1<<k))
    return F(u+k*L2,S),F(v+k*H2,S)

def atan_inv(d):
    # Two adjacent partial sums for arctan(1/d).
    m=24
    t=sum(F((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(m))
    return t,t+F(1,(2*m+1)*d**(2*m+1))

def decimal_value(x):
    with localcontext() as ctx:
        ctx.prec=23
        return Decimal(x.numerator)/x.denominator

def main():
    a,A=atan_inv(5)
    b,B=atan_inv(239)
    pi0,pi1=16*a-4*B,16*A-4*b
    lg4pi0=log_interval(4*pi0.numerator,pi0.denominator)[0]
    lg4pi1=log_interval(4*pi1.numerator,pi1.denominator)[1]
    h0=z0=z1=w0=w1=0
    for i in range(1,N+1):
        # lower and upper endpoints in units of 1/S
        h0+=S//i
        lm,lM=log_interval(i)
        rt=isqrt(S*S*i)
        zlo=S*S//(i*(rt+1))
        zhi=S*S//(i*rt)+1
        z0+=zlo
        z1+=zhi
        w0+=lm.numerator*zlo//lm.denominator
        w1+=lM.numerator*zhi//lM.denominator+1

    # Trapezoid enclosures for gamma, zeta(3/2) and -zeta'(3/2).
    gl=F(h0,S)-lM-F(1,2*N)
    gh=F(h0+N,S)-lm-F(1,2*N)+F(1,8*N*N)
    trlo,trhi=F(S,rt+1),F(S,rt)
    Zl=F(z0,S)+2*trlo-F(zhi,2*S)
    Zh=F(z1,S)+2*trhi-F(zlo,2*S)+F(3,16*N*N)*trhi
    Ml=F(w0,S)+2*(lm+2)*trlo-lM*F(zhi,2*S)
    Mh=F(w1,S)+2*(lM+2)*trhi-lm*F(zlo,2*S)+(3*lM-2)*trhi/(16*N*N)
    assert 0<Zl<Zh and 0<Ml<Mh
    a0=1+gl/2-lg4pi1/2
    a1=1+gh/2-lg4pi0/2
    wlo=F(5,3)-gh+pi0/4-F(H2,2*S)-Mh/Zl
    whi=F(5,3)-gl+pi1/4-F(L2,2*S)-Ml/Zh
    for name,x,y in [('pi',pi0,pi1),('gamma',gl,gh),('zeta(3/2)',Zl,Zh),("-zeta'(3/2)",Ml,Mh),
                     ('C_0',a0,a1),('W(0)',wlo,whi)]:
        print(name,decimal_value(x),decimal_value(y))
    assert F('0.02309570')<a0<a1<F('0.02309571')
    assert F('0.02304021')<wlo<whi<F('0.02304023')
    assert a1*(a1+whi)/2 < F('0.023082')**2
    print('0.77304021 < optimal smooth upper coefficient < 0.773082')
if __name__=='__main__':
    main()
