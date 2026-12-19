"""Integer enclosures for the small-b expansion, Python standard library.
No floating-point operations. Every reported interval has scale Q.
"""
from math import isqrt
from decimal import Decimal, getcontext

Q=10**32
terms=38
assert 2*Q*9 < 8*3**(2*terms+1)
unit_error=6*terms+2

def ceildiv(a,b):
    return -((-a)//b)

def reduced(x,y):
    # y <= x <= 2y, z=(x-y)/(x+y). Each scaled odd power
    # approximated below by p is short by <9/8 units.
    a=x-y; b=x+y
    assert 0<=3*a<=b
    p=Q*a//b
    a*=a; b*=b
    s=0
    for j in range(1,2*terms,2):
        s+=p//j
        p=p*a//b
        if not p:break
    return 2*s

ln2=reduced(2,1)

def logI(x,y=1):
    assert x>=y and y>0
    e=x.bit_length()-y.bit_length()
    if y<<e>x:e-=1
    v=e*ln2+reduced(x,y<<e)
    return v,v+(e+1)*unit_error

def quartic(x):
    return isqrt(isqrt(x*Q**3))

def compute(N=120000):
    assert N>=3
    lowA=highA=-(Q//2)
    lowB=highB=-(3*Q//4)
    s=Q
    # Previous log S and previous B=S log S - S + 1.
    oldl=oldh=oldBl=oldBh=0
    for j in range(2,N+1):
        jj=j*j
        s+=Q//jj
        # S_j is between s/Q and (s+j)/Q.
        l,h=logI(s,Q)
        h+=j
        Bl=s*l//Q-s-j+Q
        Bh=ceildiv((s+j)*h,Q)-s+Q
        lj,hj=logI(j)
        lowA+=lj//(2*(jj-1))
        highA+=ceildiv(hj,2*(jj-1))
        lowB+=lj//(j*(j-1))+j*(Bl-oldBh)//(4*(j-1))+(2*j-1)*(l-oldh)//(4*jj)
        highB+=ceildiv(hj,j*(j-1))+ceildiv(j*(Bh-oldBl),4*(j-1))+ceildiv((2*j-1)*(h-oldl),4*jj)
        oldl,oldh,oldBl,oldBh=l,h,Bl,Bh
    # Integral comparisons on the two tails.
    lowA+=(logI(N+1)[0]+Q)//(2*(N+1))
    highA+=ceildiv((N*N+1)*(hj+Q),2*N**3)
    lowB+=(lj+Q)//N+l//(4*N)
    highB+=ceildiv(hj+Q,N)+ceildiv(h+ceildiv(Q,N),4*N)+ceildiv(5*Q,4*N*N)
    Sl=s+Q//(N+1)
    Sh=s+N+ceildiv(Q,N)
    al=quartic(Sl)
    ah=quartic(Sh)+1
    return {'K_less':(lowA,highA),'K_ge':(lowB,highB),
            'K':(lowA+lowB,highA+highB),
            'A^3 I_inf':(al**3*(Sl-Q)//Q**3,ceildiv(ah**3*(Sh-Q),Q**3)),
            'A^3 I_1':(al**3//(2*Q**2),ceildiv(ah**3,2*Q**2)),
            'gap':(al**3*(Sl-3*Q//2)//Q**3,ceildiv(ah**3*(Sh-3*Q//2),Q**3))}
if __name__=='__main__':
    getcontext().prec=40
    print('Outward integer bounds with scale',Q,'and N=120000')
    for name,(l,h) in compute().items():
        assert l>0 and 0<=h-l<Q//10**8
        print(name,Decimal(l)/Q,Decimal(h)/Q,flush=True)
