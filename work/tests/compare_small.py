import math,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from finite_check import check
def front(n,k,prim=True):
  ps=[p for p in range(2,n+1) if all(p%v for v in range(2,math.isqrt(p)+1))]
  idx=[];q0=[];d0=[]
  for i,p in enumerate(ps):
    a=p
    while a<=n:
      for d in range(1,n+1):
        idx.append(i);q0.append(a);d0.append(d)
      if prim: break
      a*=p
  q=np.array(q0);d=np.array(d0);A=coo_matrix((np.ones(len(idx)),(idx,np.arange(len(idx)))),shape=(len(ps),len(idx))).toarray()
  r=linprog(-np.log(q), A_ub=np.vstack((q*d,1/d,A)), b_ub=np.r_[n,k,np.ones(len(ps))],method='highs')
  assert r.success
  return -r.fun, -r.ineqlin.marginals[:2], [(int(q[i]),int(d[i]),round(x,4)) for i,x in enumerate(r.x) if x>1e-9]
if __name__=='__main__':
 stats,best=check(45)
 for n in range(3,46):
  F,prices,sol=front(n,1,False)
  if math.log(best[1][n][0])>=F-.01:print(n,best[1][n],round(math.log(best[1][n][0])-F,5),prices,sol)
