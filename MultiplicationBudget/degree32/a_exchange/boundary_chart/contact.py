"""Contact through order four at the sole necessary angular K=0 boundary basepoint."""
from series import Project, here, json


def cleared(m,x):
    d=x.to_dict();low=min(e[0]-e[2] for e in d);return m.r.from_dict({(e[0]-e[2]-low,e[1],0,*e[3:]):v for e,v in d.items()})


def main():
    m=Project('universal');_,rr=m.solve(2);fs=[cleared(m,row[2]) for row in rr[:2]];X=list(m.r.gens());names=list(m.r.names());v={str(s):x for s,x in zip(names,X)};K,l=X[:2];p=v['S14']-4*v['a'];at=X[:];at[names.index('R15')]=-p*l
    # Coefficients of k^i delta^j in f(k,l0+delta) at the basepoint R15=-p*l0.
    def table(f):
        from math import comb
        out={};D=f.to_dict()
        for i in range(5):
            for j in range(5-i):
                terms={(*[0],e[1]-j,*e[2:]):c*comb(int(e[1]),j) for e,c in D.items() if e[0]==i and e[1]>=j}
                out[i,j]=m.r.from_dict(terms).compose(*at,ctx=m.r)
        return out
    A,B=map(table,fs);print('zero and slope',[(len(t[0,0]),str(t[0,1].factor())[:200]) for t in (A,B)],flush=True)
    def tangent(A,c,N):
        powers=[[m.z]*(N+1) for _ in range(N+1)];powers[0][0]=m.one
        for j in range(1,N+1):
            for n in range(j,N+1):powers[j][n]=sum((powers[j-1][n-i]*v for i,v in enumerate(c,1) if i<=n),m.z)
        return sum((a*powers[j][N-i] for (i,j),a in A.items() if i+j<=N),m.z)
    # Scale K by the (possibly parameter-dependent) unit slope to avoid rational functions.
    slope=B[0,1];assert not A[0,0] and not B[0,0] and slope
    # With K = slope^2 * t, each implicit L coefficient has at least one factor of slope.
    A={key:v*slope**(2*key[0]) for key,v in A.items()};B={key:v*slope**(2*key[0]) for key,v in B.items()}
    c=[];ok=[]
    for n in range(1,5):
        d=tangent(B,c,n);q,rem=divmod(-d,slope)
        if rem:
            print('nonpolynomial at degree',n,'den',str(slope.factor())[:200],'num terms',len(d),flush=True);break
        c.append(q);x=tangent(A,c,n);print(n,'lift coefficients',len(q),'residue terms',len(x),flush=True);ok.append(not x)
    assert ok==[True]*4
    return ok
