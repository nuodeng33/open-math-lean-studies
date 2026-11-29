import json,sys,os
from pathlib import Path
import numpy as np
from scipy.linalg import qr

OPS=((1,1),(2,2),(3,3),(2,4),(5,5),(5,6))
DEGS=(0,1,2,4,8,10,20,30)

def polynomials(params):
    z=params[0]*0
    gs=[np.array([1+z]),np.array([z,1+z])]
    cursor=0
    for left,right in OPS:
        ff=[]
        for k in (left,right):
            f=gs[k].copy()
            for j in range(1,k):
                f[:len(gs[j])]+=params[cursor]*gs[j]
                cursor+=1
            ff.append(f)
        gs.append(np.convolve(*ff))
    assert cursor==27
    return gs

def compose(params):
    gs=polynomials(params)
    h=np.zeros(31, dtype=params.dtype)
    for g,c in zip(gs,params[27:]): h[:len(g)] += c*g
    return h

def jac(params):
    out=[]
    for j in range(len(params)):
        z=params.astype(complex);z[j]+=1j*1e-20
        out.append(compose(z).imag/1e-20)
    return np.column_stack(out)

def generate(src,dst):
    a=np.array(json.loads(src.read_text())["params"])
    gs=polynomials(a)
    p=gs[-1].copy(); w=np.zeros(8); w[-1]=1
    for k in reversed(range(7)):
        w[k]=-p[DEGS[k]]; p[:len(gs[k])] += w[k]*gs[k]
    params=np.r_[a,w]
    J=jac(params)
    active=list(map(int,qr(J,pivoting=True,mode="economic")[2][:31]))
    # Round to dyadics, then recompute the preconditioner at the rounded center.
    B=2**48
    num=[int(round(B*x)) for x in params]
    c=np.array(num,dtype=float)/B
    J=jac(c)[:,active]
    R=np.linalg.inv(J)
    Rnum=[[int(round(B*a)) for a in row] for row in R]
    data={"degree":30,"precision_bits":48,"radius_bits":31,"target_radius_bits":56,
          "left_right":[list(t) for t in OPS],"center":num,"index":active,"preconditioner":Rnum}
    dst.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('condition∞',np.linalg.cond(J,np.inf),'normR∞',np.linalg.norm(R,np.inf),'center residual',max(abs(compose(c)-np.eye(1,31,30)[0])))

if __name__=='__main__':generate(Path(sys.argv[1]),Path(sys.argv[2]))
