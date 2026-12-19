"""Independent checks of the third term and the length transition.
The interval and merger tests use Fraction. The last price comparison is
floating point and is only a numerical stress test.
"""
from fractions import Fraction as Q
from math import isqrt,ceil,pi,log,prod
from itertools import product
from collections import Counter
import numpy as np

def cut(i,j):
    return Q(i*j,i+j)

def interval(d):
    return cut(d-1,d),cut(d,d+1)

def line(d,s):
    return Q(1,d)-s/(d*d)

def integral(d,l,r):
    # Integral of Q_d(s)/s^3 over [l,r].
    def primitive(x):
        return -1/(2*d*x*x)+1/(d*d*x)
    return primitive(r)-primitive(l)

def miss(d):
    l,r=interval(d)
    k=cut(d-1,d+1)
    gap=integral(d,l,r)-integral(d-1,l,k)-integral(d+1,k,r)
    assert gap==Q(1,d*d*(d*d-1)**2)
    return gap

def degree(s):
    d=max(1,int(2*s))
    while interval(d)[1]<s:d+=1
    while interval(d)[0]>s:d-=1
    return d

def check_merge(i,j):
    assert 2<=i<=j
    # Original i*j copies consume 1 at the larger target. The other
    # homogeneous allocation uses the same auxiliary a and source v.
    # Cancel the common factor 1/(a^2*v^4) in the source density.
    big=Q(1,(i*j)**3)
    small=Q(1,i**3)
    fraction=Q(i-1,j**3)
    mixed=Q(1,j*(i*j)**2)
    assert big+fraction*small==mixed
    assert i*j*big==j*mixed
    assert i*fraction*small==(i-1)*mixed
    # Check the arithmetic progression partition in the induced coordinate.
    if i*j<=300:
        for x in range(i*j):
            assert (x%i!=0)+sum(x==t*i for t in range(j))==1
    assert (i-1)*(Q(1,i**3)+Q(1,2*i*i))<1

def available(L,d):
    if d<=L:return (1,d)
    for i in range(2,isqrt(d)+1):
        if d%i==0 and i+d//i-1<=L:return i,d//i
    return None

def intervals(L):
    B=L//2
    cutoff=Q(B*B,16)
    found=Counter()
    pairs=set()
    for d in range(L+1,degree(cutoff)+1):
        l,r=interval(d)
        r=min(r,cutoff)
        if l>=r:continue
        pair=available(L,d)
        candidates=[]
        if pair:
            candidates=[(l,r,*pair)]
            found['split']+=1
        elif available(L,d-1) and available(L,d+1):
            k=cut(d-1,d+1)
            candidates=[(l,min(k,r),*available(L,d-1)),(max(l,k),r,*available(L,d+1))]
            found['isolated']+=1
        else:
            found['fallback']+=1
            # Subdivide exactly at changes of ceil(4s/B) and of j.
            for i in range(ceil(4*l/B),ceil(4*r/B)+1):
                a=max(l,Q((i-1)*B,4));b=min(r,Q(i*B,4))
                if a>=b:continue
                for j in range(degree(a/i),degree(b/i)+1):
                    left,right=interval(j)
                    candidates.append((max(a,left*i),min(b,right*i),i,j))
        endpoint=l
        for l0,r0,i,j in sorted(candidates):
            if l0>=r0:continue
            assert endpoint==l0,(L,d,l0,endpoint)
            endpoint=r0
            assert 1<=i<=j and i+j-1<=L
            if i>1:
                pairs.add((i,j))
                li,ri=interval(i)
                assert li<=l0/j<=r0/j<=ri,(L,d,l0,r0,i,j)
            for s in (l0,r0):
                assert line(i*j,s)>0
                assert (line(d,s)-line(i*j,s))*s*L*L<=100
        assert endpoint==r
    for pair in pairs:check_merge(*pair)
    print('L',L,'two-size',found['split'],'isolated',found['isolated'],
          'consecutive',found['fallback'],'merge pairs',len(pairs),flush=True)
    return sum(found.values()),len(pairs)

def arithmetic(N=2000000):
    # Independent sieve of greatest prime divisors.
    g=np.ones(N+1,dtype=np.int32)
    for p in range(2,N+1):
        if g[p]==1:g[p::p]=p
    for B in range(3,100):
        for d in range(2*B+1,isqrt(B**3)+1):
            if g[d]<=B:assert available(2*B,d)
    for L in (64,128,512,2048,8192,32768,131072):
        D=np.nonzero(g>L)[0].astype(float)
        D2=D*D
        value=(1/(D2*(D2-1)**2)).sum()*L**5*log(L)
        # Omitting d>N costs <= 2/(5N^5) before rescaling.
        print('Large-prime sum times L^5 log L',L,format(value,'.9f'))
    print('Asymptotic constant',format(pi**6/4725,'.9f'),flush=True)

def check_prices():
    # Independently maximize over all h and d|h at perturbed points around
    # integer boundaries and bands. The formulas use floating point.
    A=(pi*pi/6)**0.25
    size=500
    a=np.r_[0.,np.cumsum(1/np.arange(1,300000,dtype=float)**2)**0.25]
    H,D=map(np.array,zip(*[(h,d) for d in range(1,size+1) for h in range(d,size+1,d)]))
    count=0;maximum=0.
    points=[1.0]
    rng=np.random.default_rng(97013)
    for j in range(1,size):
        for w in (j,j*a[j],j*a[j-1],j*A):
            for ratio in [1.-1.e-7,1.+1.e-7]:
                if 1<=w*ratio<=size:points.append(w*ratio)
    points.extend(rng.uniform(1,size,3000))
    for w in points:
        valid=H<=w
        h=H[valid];d=D[valid];v=w/h
        eps=.001/w
        idx=np.searchsorted(a,v,side='right')
        # Avoid any use of a numerically truncated band near a_infty.
        if np.any((idx==len(a))&(v<A)):continue
        price=np.where(v>=A,0,1/idx+eps*(idx*v**3/(idx-1)-(2*idx-1)/(idx*idx*v)))
        value=np.minimum(1,2*eps*v)+np.maximum(0,1-eps*((h/d)*v**3+d/(h*v)))
        score=h*(value-price)/d
        j=int(w)
        while j>=2 and w<j*a[j-1]:j-=1
        chose=(h==j)&(d==1)
        residual=score.max()-score[chose][0]
        maximum=max(maximum,residual)
        assert residual<1.e-8,(w,j,score.max(),residual)
        count+=len(h)
    print('Interior price comparisons',count,'max numerical residual',maximum)
if __name__=='__main__':
    for d in range(2,2002):miss(d)
    print('2000 one-line omissions integrated exactly')
    totals=[intervals(L) for L in (64,65,96,127,128,256,500,777,1024)]
    print('Exact subdivided intervals',sum(x[0] for x in totals),'merge pairs',sum(x[1] for x in totals))
    arithmetic()
    check_prices()
    print('All checks passed.')
