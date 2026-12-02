"""The six n=0 values of the horizontal parameter."""
from functools import lru_cache
import json
from pathlib import Path
from d1_horizontal_upper import universal_rows


CASES=(
    ('finite',(0,0,0,0,0),36,0),
    ('escape',(1,1,0,-1,-3),2,0),
    ('infinite',(1,2,-1,-4,-3),2,-1),
)


@lru_cache(None)
def system(mode):
    C,raw=universal_rows(with_last=True,free_residues=True)
    V=list(C.gens());u,v,s,t,g,A,B,k,l=V[:9]
    n,b0=V[C.names().index("P9")],V[C.names().index("P13")]
    if mode=='finite':
        top=3*n*(v+s/2)-3*b0
        def change(f):
            dd=f.to_dict();degree=int(f.degrees()[1]);ans=C.constant(0)
            for j in range(degree+1):
                cc={kk[:1]+(0,)+kk[2:]:c for kk,c in dd.items() if kk[1]==j}
                if cc:ans+=C.from_dict(cc)*u**(degree-j)*top**j
            return ans
        f=[change(p) for p in raw]
        for i in (2,3,4):
            while not f[i]%n:f[i]=f[i]/n
        return C,f
    if mode=='infinite':
        a,b=A-2*k,B-2*l
        pols=[raw[0],a*raw[1]-b*raw[0],raw[2],
              a*raw[3]-b*raw[2],raw[4],raw[5]]
        def chart(f):
            d=int(f.degrees()[1]); data=f.to_dict();out=C.constant(0)
            for j in range(d+1):
                terms={kk[:1]+(0,)+kk[2:]:c for kk,c in data.items() if kk[1]==j}
                if terms:out+=C.from_dict(terms)*(b*u+a*v)**j*a**(d-j)
            return out
        return C,[chart(f) for f in pols]
    return C,raw


def initial(C,f,case,extra=0):
    mode,w,_,_=case; jn=C.names().index("P9")
    def weight(k):return int(k[jn])+sum(int(a)*b for a,b in zip(k[:5],w))
    dd=f.to_dict();mm=min(map(weight,dd))
    return C.from_dict({k[:jn]+(0,)+k[jn+1:]:v for k,v in dd.items() if weight(k)==mm+extra}),mm


def verify():
    from d1_native_rur import F,p
    from d1_nzero_jets import angular_identity
    from flint import nmod_poly
    angular_identity()
    cert=json.loads(Path(__file__).with_name("d1-nzero-rur.json").read_text())
    params=cert["params"]
    for i,case in enumerate(CASES):
        C,rows=system(case[0]);entry=cert["entries"][i]
        F.m=modulus=nmod_poly(entry['modulus'],p);size=case[2]
        assert modulus.degree()==size and modulus.gcd(modulus.derivative()).degree()==0
        angles=[F(nmod_poly(q,p)) for q in entry["coordinates"]]
        tot=F(1)
        for r in angles:tot*=r
        scalar=sum((a*b for a,b in zip(angles,(31,47,53,89,331))),F(0))+781/tot
        assert not scalar-F(nmod_poly([0,1],p))
        z=angles+list(map(F,params));cache={}
        def val(f):
            result=F(0)
            for e,c in f.to_dict().items():
                a=F(int(c.numerator)*pow(int(c.denominator),-1,p)%p)
                for j,ex in enumerate(e):
                    if ex:
                        if (j,ex) not in cache: cache[j,ex]=z[j]**int(ex)
                        a*=cache[j,ex]
                result+=a
            return result
        ff=[initial(C,f,case)[0] for f in rows]
        assert not any(val(f) for f in ff[:5])
        M=[[val(f.derivative(j)) for j in range(5)] for f in ff[:5]]
        def solve(rhs):
            mat=[row[:]+[v] for row,v in zip(M,rhs)]
            for j in range(5):
                a=next(a for a in range(j,5) if mat[a][j].v.gcd(modulus).degree()==0)
                mat[j],mat[a]=mat[a],mat[j];iv=mat[j][j].inv()
                mat[j]=[c*iv for c in mat[j]]
                for a in range(5):
                    if a!=j:
                        c=mat[a][j];mat[a]=[u-c*v for u,v in zip(mat[a],mat[j])]
            return [row[-1] for row in mat]
        solve([F(1)]*5)
        if i<2:
            assert initial(C,rows[5],case)[1]==0
            val(ff[5]).inv()
        else:
            assert initial(C,rows[5],case)[1]==-3 and not val(ff[5])
            df=[initial(C,f,case,1)[0] for f in rows]
            dd=[initial(C,f,case,2)[0] for f in rows]
            first=solve([-val(f) for f in df[:5]])
            def directional(f,d):
                return sum((val(f.derivative(j))*d[j] for j in range(5)),F(0))
            assert not val(df[5])+directional(ff[5],first)
            const=[]
            for ii in range(6):
                hess=sum((first[a]*first[b]*val(ff[ii].derivative(a).derivative(b))
                          for a in range(5) for b in range(5)),F(0))
                const.append(val(dd[ii])+directional(df[ii],first)+hess/2)
            second=solve([-v for v in const[:5]])
            (const[5]+directional(ff[5],second)).inv()
        print(case[0],"n=0 simple sheets",size,"Y15 valuation",case[3],flush=True)
    assert sum(case[2] for case in CASES)==40
    print("All 40 sheets; over the six conjugate n=0 places the total pole degree is 12.")

if __name__=='__main__':verify()
