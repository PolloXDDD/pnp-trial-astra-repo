import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sys, pathlib, time
def run(M,H,span=2):
  # A lower certificate allocates a fixed fraction to each preimage of a source interval.
  t=time.monotonic()
  k=(span-1)*M
  jj=np.arange(M,M+k); vs=jj/M
  hvs=[]; coef=[]; rows=[]; cols=[]; weights=[]
  for j in range(M,M+k):
    for h in range(1,H+1):
      if h*(j+1)>H*M: break
      hh=h*h
      ind=len(coef)
      hvs.append((h,j))
      coef.append(((M/j)**3-(M/(j+1))**3)/(3*hh))
      rows.append(j-M);cols.append(ind);weights.append(1/hh)
      for s in range(h*j,h*(j+1)):
        rows.append(k+s-M);cols.append(ind);weights.append(1)
  A=coo_matrix((weights,(rows,cols)),shape=(k+M*(H-1),len(coef))).tocsr()
  b=np.r_[vs**4,np.ones((H-1)*M)]
  c=np.array(coef)
  res=linprog(-c,A_ub=A,b_ub=b,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  assert res.success,res.message
  print(M,H,span,'rows,cols,nnz',*A.shape,A.nnz,'nonzero',(res.x>1e-12).sum(), 'time',time.monotonic()-t)
  # Translate discrete dual prices to continuous normalized price A(v).
  y=-res.ineqlin.marginals[:k]
  for tpe in range(3):
    if tpe==0: yl=y*M*vs**4
    if tpe==1: yl=y*M*(vs+.5/M)**4
    if tpe==2: yl=y/(((M/jj)**3-(M/(jj+1))**3)/3)
    aa=np.maximum(0,np.minimum(1,yl))
    s=np.arange(M,H*M)
    target=np.zeros_like(s,dtype=float)
    for h in range(1,H+1):
       ind=s//h-M
       target=np.maximum(target,np.where(ind<0,0,np.where(ind>=k,h,h*(1-aa[np.clip(ind,0,k-1)]))))
    up=1+aa.sum()/M+(target*(((M/s)**3-(M/(s+1))**3)/3)).sum()+1/(2*H*H)
    print(tpe,"lb",1-res.fun,"up",up,"gap",up-(1-res.fun))
  path=pathlib.Path(__file__).parent
  np.savez(path/f'limit_{M}_{H}_{span}.npz',x=res.x,hvs=hvs,a=aa)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
