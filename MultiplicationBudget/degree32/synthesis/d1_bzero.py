"""Weighted B=0 charts of the horizontal D1 curve in characteristic zero."""
from functools import lru_cache
from fractions import Fraction as Q
from d1_horizontal_upper import universal_rows


# Coordinates are (T6,T5,C'4,t,g) or (T6,T5,shifted octic coordinate).
CASES=(
    ('s',(1,-3,-2,-4,-2),2,4,-7),
    ('s',(0,1,-1,-4,-3),2,2,-3),
    ('s',(0,-1,0,-1,-1),1,1,-3),
    ('s',(0,-1,-1,-2,-1),1,3,-3),
    ('s',(-1,-1,0,-3,-3),2,2,-5),
    ('s',(-1,-1,-2,-5,-3),2,6,-5),
    ('q',(0,0,1),2,8,0),
    ('z',(-1,0,0),2,4,-4),
    ('z',(-3,1,-1),4,4,-8),
    ('z',(-3,1,-2),3,6,-7),
)


@lru_cache(None)
def system(mode):
    C,raw=universal_rows(with_last=True,free_residues=True)
    V=list(C.gens());u,v,s,t,g,A,B,k,l=V[:9]
    n,b0=V[list(C.names()).index("P9")],V[list(C.names()).index("P13")]
    T9=n-(A-k)*v-(B-l)*u
    T3=n+k*v+l*u
    qnum=b0+u*v/3-n*s/2
    f,h,b6,b5,b3,h17=raw
    if mode=='s':return C,raw[:5],[(h17,B),(u*h17-T9*f,B*u),(v*h17-T9*h,B*v)]
    hc=v*f-u*h
    lc=b3-l*b6-k*b5
    qs=[hc,n*b6-u*lc,n*b5-v*lc]
    ends=[(u*h17-T9*f,B*u),(v*h17-T9*h,B*v)]
    if mode=='q':
        qs[0]=n**4*hc-qnum*(v*b6-u*b5)
        ends=[(n**4*(v*h17-T9*h)-qnum*(v*b3-T3*b5),n**4*B*v)]
    top=(2 if mode=='q' else -2)*(b0+u*v/3)-2*n*s
    def change(f):
        data=f.to_dict();d=int(f.degrees()[2]); ans=C.constant(0)
        for j in range(d+1):
            col={key[:2]+(0,)+key[3:]:value for key,value in data.items() if key[2]==j}
            if col:ans+=C.from_dict(col)*n**(d-j)*top**j
        return ans,d
    ret=[]
    for a,b in ends:
        aa,i=change(a);bb,j=change(b);m=min(i,j)
        ret.append((aa*n**(j-m),bb*n**(i-m)))
    return C,[change(f)[0] for f in qs],ret


def initial(C,f,case,extra=0):
    mode,w,e,_,_=case; ww=w+(0,)*(5-len(w))
    def weight(k):return e*int(k[6])+sum(int(a)*b for a,b in zip(k[:5],ww))
    terms=f.to_dict();minim=min(map(weight,terms))
    return C.from_dict({k[:6]+(0,)+k[7:]:v for k,v in terms.items() if weight(k)==minim+extra}),minim


def sign_loss(C,fs,case,which):
    """The fifth-minus-target initial vanishes identically on the face."""
    u,v,s,t,g,A,B,k,l=list(C.gens())[:9];n=C.gens()[C.names().index("P9")]
    rows=[initial(C,f,case)[0] for f in fs]
    h0,h1,X,Y,Z,P=rows
    if which==1:
        # ug=sn/2; adding l*ug to the third low equation gives (ls+g)n.
        assert 2*X==n**3*(2*u*g-s*n)
        assert 2*Z==n**3*(2*u*g*l+s*l*n+2*g*n)
        assert 2*h0==s*s*n-u*t
        assert 2*P==-u*t*l-s*s*l*n-t*n
        # Thus g=-ls, 2lu=-n, ut=s²n, and P=0.
    else:
        a=A-2*k
        form=(4*(u*v)**2/9+u*v*s*n/3+3*s*s*n*n/8)
        rem=u*v/3+s*n/2
        assert X==n*(a*form+n*n*(u*g-rem))
        assert Y==n*(-2*l*form+n*n*v*g)
        assert Z-l*X-k*Y==n*(-4*l*a*form+2*l*n*n*rem)
        assert P+l*h0+(A-k)*h1==-l*(8*u*t-5*s**3*a)/8
        assert 8*h1==-4*v*t+5*s**3*l
        # 2aF=n² rem, so 2lu=av; then vt=5s³l/4 gives P=0.


def verify():
    import json
    from pathlib import Path
    from flint import nmod_poly
    from d1_native_rur import F,p
    from d1_chart import trim_series
    root=Path(__file__).parent
    Y=json.loads((root/'d1-820-rur.json').read_text())['Y']
    cert=json.loads((root/'d1-bzero-rur.json').read_text())
    gamma=(7*Y[2]*Y[3]-8*Y[5])*pow(15,-1,p)%p
    x=(-gamma*pow(Y[3],-1,p))%p
    A=(x+Y[2])*pow(4,-1,p)%p;k=(Y[2]-3*A)*pow(2,-1,p)%p;l=Y[3]*pow(2,-1,p)%p
    chi=l*(A-2*k)%p;assert chi
    F.m=nmod_poly([0,1],p);c=list(map(F,[1,0,A,0,0,chi,0,0,0]))
    _,T=trim_series(list(map(F,Y)),c,7);c[6]=2*T[6]/3;c[7]=2*T[7]/3
    W,T=trim_series(list(map(F,Y)),c,13)
    pa={i:Y[i] for i in range(4,18) if i!=5}
    pa[9],pa[13]=int(T[9].v[0]),int(W[13].v[0])
    params=[A,0,k,l]+list(pa.values());counts=[]
    for i,case in enumerate(CASES):
        mode,weight,e,count,order=case
        C,rows,ends=system(mode);dim=len(weight)
        F.m=modulus=nmod_poly(cert[i]['modulus'],p)
        assert modulus.degree()==count and modulus.gcd(modulus.derivative()).degree()==0
        ang=[F(nmod_poly(v,p)) for v in cert[i]['coordinates']]
        assert len(ang)==dim
        tot=F(1)
        for z in ang:tot*=z
        multipliers=(31,47,53,89,331,781)
        assert not sum((ang[j]*multipliers[j] for j in range(dim)),F(0))+multipliers[dim]/tot-F(nmod_poly([0,1],p))
        z=ang+[F(0)]*(5-dim)+list(map(F,params))
        powers={}
        def value(f):
            out=F(0)
            for exp,c in f.to_dict().items():
                y=F(int(c.numerator)*pow(int(c.denominator),-1,p))
                for j,vv in enumerate(exp):
                    if vv:
                        if (j,vv) not in powers:powers[j,vv]=z[j]**int(vv)
                        y*=powers[j,vv]
                out+=y
            return out
        initials=[initial(C,f,case)[0] for f in rows]
        assert all(not value(f) for f in initials)
        mat=[[value(f.derivative(j)) for j in range(dim)]+[-value(initial(C,f0,case,1)[0])]
             for f,f0 in zip(initials,rows)]
        for j in range(dim):
            krow=next(a for a in range(j,dim) if mat[a][j].v.gcd(modulus).degree()==0)
            mat[j],mat[krow]=mat[krow],mat[j]
            inv=mat[j][j].inv();mat[j]=[v*inv for v in mat[j]]
            for a in range(dim):
                if a!=j:
                    v0=mat[a][j];mat[a]=[aa-v0*bb for aa,bb in zip(mat[a],mat[j])]
        options=[]
        for num,den in ends:
            a,ma=initial(C,num,case);b,mb=initial(C,den,case)
            options.append((ma-mb,num,a,b))
        power,realnum,a,b=max(options,key=lambda pack:pack[0])
        value(b).inv()
        if i in (1,5):
            assert power+1==order and not value(a) and e==2
            sign_loss(C,rows+[realnum],case,i)
            lin=initial(C,realnum,case,1)[0]
            (value(lin)+sum((value(a.derivative(j))*mat[j][-1] for j in range(dim)),F(0))).inv()
        else:
            assert power==order
            value(a).inv()
        counts.append(-count*Q(order,e))
        print(mode,weight,"simple angular sheets",count,"normalized output order",order,flush=True)
    assert sum(case[3] for case in CASES)==40 and sum(counts)==79
    print("B=0: all 40 sheets, total Y15 pole degree 79.")


if __name__=='__main__':verify()
