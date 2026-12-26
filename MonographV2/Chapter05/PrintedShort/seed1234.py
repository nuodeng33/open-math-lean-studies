"""Independent finite arithmetic replay of Chapter 5 §5.11.
Requires NumPy. Only integer arithmetic is used. This is supplementary
evidence for the printed residues; formal template proofs are separate.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','OMP_NUM_THREADS'):os.environ[key]='1'
import numpy as np, json, hashlib
from pathlib import Path
P=1009
TABLE=(
 ((1,1,2,5,7,9,9),136,455,560),
 ((1,1,2,5,7,8,8),136,118,659),
 ((1,1,2,5,7,7,7),136,813,522),
 ((1,2,2,7,8,8,8),176,735,576),
 ((1,2,3,6,8,8,8),192,609,884),
 ((1,1,2,4,5,5,5),128,892,888),
 ((1,2,3,6,7,7,7),192,552,390),
 ((2,2,4,8,9,9,9),256,569,366),
)
def digest(a):
    return hashlib.sha256(np.asarray(a,dtype='<u2',order='C').tobytes(order='C')).hexdigest()
def det(a,bs=48,record=False):
    n=len(a)
    assert a.shape==(n,n) and a.max()<P and a.min()>=0
    assert 2*n*P*P<2**63
    m=np.asarray(a,dtype=np.int64).copy()
    acc=1
    perm=np.arange(n)
    for base in range(0,n,bs):
        stop=min(n,base+bs)
        for j in range(base,stop):
            sel=np.flatnonzero(m[j:,j])
            assert len(sel)>0,'singular'
            pivot=j+sel[0]
            if pivot!=j:
                m[[j,pivot]]=m[[pivot,j]]
                perm[[j,pivot]]=perm[[pivot,j]]
                acc=-acc
            v=int(m[j,j])
            acc=acc*v%P
            f=m[j+1:,j]*pow(v,-1,P)%P
            m[j+1:,j+1:stop]=(m[j+1:,j+1:stop]-f[:,None]*m[j,j+1:stop])%P
            m[j+1:,j]=f
        for j in range(base+1,stop):
            m[j,stop:]=(m[j,stop:]-m[j,base:j]@m[base:j,stop:])%P
        if stop<n:
            m[stop:,stop:]=(m[stop:,stop:]-m[stop:,base:stop]@m[base:stop,stop:])%P
    L=np.tril(m,-1)+np.eye(n,dtype=np.int64)
    U=np.triu(m)
    if record:assert np.array_equal((L@U)%P,a[perm])
    packed={'perm':perm.tolist(),'diag':np.diag(U).tolist(),'lh':digest(L),'uh':digest(U)}
    if record:packed.update(L=L.tolist(),U=U.tolist(),V=a.tolist())
    return acc,packed

def data(w,d6):
    state=1234
    def draw(n):
        nonlocal state
        vals=[]
        for _ in range(n):
            state=(48271*state)%2147483647
            vals.append(state%P)
        return np.array(vals,dtype=np.int64)
    N=sum(w)
    u=w[-1]
    grids=np.zeros((N,d6),dtype=np.int64)
    for j in range(w[0]):grids[j,j]=1
    gates=[]
    n=w[0];d=w[0]
    for z in range(1,7):
        hi=d6>>(6-z);delta=hi-d
        assert hi>=2*d
        for g in range(n,n+w[z]):
            src1,src2,dst1,dst2=[(draw(delta+1),draw(n)) for side in range(4)]
            for shift,c in (src1,src2):
                grids[g,:hi]+=np.convolve(shift,(c@grids[:n,:d])%P)
            grids[g]%=P
            gates.append((g,n,d,hi,(dst1,dst2)))
        n+=w[z];d=hi
    readout=np.array([draw(N) for _ in range(u)])
    L=u*N+N*N-sum(j*j for j in w)
    heights=[(L+j)//u for j in range(u)]
    assert sum(heights)==L
    return grids,gates,readout,L,heights

def adjoint(V,gates,readout,L,heights):
    N=len(V);u=len(readout)
    J=np.zeros((L,L),dtype=np.int64)
    start=0
    for j,h in enumerate(heights):
        adj=np.zeros((N,h),dtype=np.int64);adj[:,0]=readout[j]
        J[j*N:(j+1)*N,start:start+h]=V[:,:h]
        row=u*N
        for g,n,_,_,sides in reversed(gates):
            for shift,c in sides:
                v=np.convolve(adj[g],shift)[:h]%P
                for t in range(n):
                    J[row+t,start:start+h]=np.convolve(v,V[t,:h])[:h]%P
                row+=n
                adj[:n]=(adj[:n]+c[:,None]*v)%P
        assert row==L
        start+=h
    return J

def forward(V,gates,readout,L,heights):
    # Values are packed at radix 2^64 with no interlane carry. Even a sum
    # of two products of 256 coefficients and 43 weighted terms fits.
    assert 2*256*43*P**3 < 2**63
    def pack(xs):return int.from_bytes(np.asarray(xs,dtype='<u8').tobytes(),'little')
    def low(a,h):return np.frombuffer((a% (1<<(64*h))).to_bytes(8*h,'little'),dtype='<u8')%P
    N=len(V);u=len(readout);basis=[pack(v) for v in V]
    jet=[{} for _ in range(N)]
    for g,n,d,hi,sides in gates:
        dst={}
        for b,(shift,c) in enumerate(sides):
            scale=pack(shift)
            for t in range(n):
                dst[g,b,t]=scale*basis[t]
                if c[t]:
                    for idx,v in jet[t].items():dst[idx]=dst.get(idx,0)+int(c[t])*v*scale
        jet[g]={j:pack(low(v,hi)) for j,v in dst.items()}
    keys=[(g,b,t) for g,n,_,_,_ in reversed(gates) for b in range(2) for t in range(n)]
    assert len(keys)+N*u==L
    J=np.zeros((L,L),dtype=np.int64)
    base=0
    for j,h in enumerate(heights):
        J[j*N:(j+1)*N,base:base+h]=V[:,:h]
        c=[int(a) for a in readout[j]]
        for k,key in enumerate(keys):
            v=sum(c[t]*jet[t][key] for t in range(N) if key in jet[t])
            J[N*u+k,base:base+h]=low(v,h)
        base+=h
    return J

def main():
    rows=[]
    out=Path('original-determinants')
    out.mkdir(exist_ok=True)
    for i,(w,cap,v0,j0) in enumerate(TABLE):
        V,gates,r,L,h=data(w,cap)
        small,proof=det(V[:,:len(V)],record=True)
        assert small==v0
        a=adjoint(V,gates,r,L,h)
        b=forward(V,gates,r,L,h)
        assert np.array_equal(a,b)
        large,plu=det(a)
        assert large==j0
        row=dict(row=i,widths=w,d6=cap,N=len(V),L=L,seed=1234,p=P,detV=small,detJ=large,
            V_sha256=digest(V[:,:len(V)]),J_sha256=digest(a),J_PLU=plu,matched_matrices=True)
        (out/f'V{i}.json').write_text(json.dumps(proof,separators=(',',':')),encoding='utf8')
        rows.append(row)
        print(i,len(V),L,small,large,row['V_sha256'],row['J_sha256'],flush=True)
        (out/'replay.json').write_text(json.dumps(rows,indent=1),encoding='utf8')
    print('All 8 exact determinant pairs and both directions verified on original input.',flush=True)
if __name__=='__main__':main()
