"""J49: A/C joint exterior. Exact seven-variable physical 8:6 diamond.
python-flint 0.9.0 only; optional --cross needs the pinned synthesis code.
The separate C input is theorem J48, not numerically sampled here.
"""

from flint import fmpq as Q, fmpq_poly as P, fmpq_mat as Mat, fmpq_mpoly_ctx as Context
import sys
if not __debug__:raise RuntimeError("Please enable assertions.")
def fs6(Z):
    G,j,U,V,Y,L=Z
    p2=G+Y*V-L*U-2*Y
    p1=j+G-L*V-2*U
    p0=p2+Y*j-L*G-2*Y*V-U*U/2
    O=2*L*p0+4*Y*p1+2*U*p2+2*Y*V*j+G*G
    O6=2*U*p0+2*Y*V*p1+2*G*p2+Y*j*j
    O5=2*V*p0+2*G*p1+2*j*p2
    O3=2*j*p0+2*p1*p2
    F=[-p1-p2+L*j+2*G+U*V,
       -2*p0-2*Y*p1+2*L*p2+4*Y*j+2*U*G+Y*V*V,
       -p0+L*p1+2*p2+U*j+V*G,
       2*p0+U*p1+V*p2+G*j]
    s=U-Y-1+2*L;v=V+1+2*L; h=j+Y+2-6*L
    r=-2*j+2*V+2*U-4*L
    return F,(O,O6,O5,O3),(s,v,h,r,Y)
def ff(Z,tg):
    F,(o,o6,o5,o3),(s,v,h,r,Y)=fs6(Z[:6])
    c8,c6,c5,c3=tg
    o=o+c8
    H6=o6+2*o+c6
    H5=o5+2*o+c5
    H3=o3-6*o+c3
    return F+[2*v*H6-o*(h+3*s+3*v),s*H5-v*H6,s*H3-h*H6]

def guards(Z):
    s,v,h,r,Y=fs6(Z[:6])[-1]
    an=h+3*s-v; bn=h-s+3*v
    hp=16*s*v+8*s*an+8*v*bn+6*an*bn
    he=16*s*v+2*an*bn
    return [s,v,r,Y,h+3*s+3*v,hp,he,Z[6]*r]
def equations(Z,A,B):
    t=Z[6]
    Y=Z[4]
    r=-2*Z[1]+2*Z[3]+2*Z[2]-4*Z[5]
    c=t**7*Y**4*r
    return ff(Z,[A*c,B*t*t*Y*c,0,0])

W=10**30
def rnd(x):
    return Q(x.p*W//x.q,W)
def matgrid(B):
    return Mat([[rnd(x) for x in row] for row in B.tolist()])
def norm(m):
    return max(sum(map(abs,row)) for row in m.tolist())
def ev(vals,h):
    q=0
    for x in reversed(vals):q=x+h*q
    return q
def polys(A0,B0,A1,B1):
    ctx=Context.get(['s'+str(i) for i in range(7)]+['u'],ordering='lex')
    z=list(ctx.gens());u=z.pop()
    F=equations(z,A0+(A1-A0)*u,B0+(B1-B0)*u)
    G=guards(z)
    return [p.to_dict() for p in F],[p.to_dict() for p in G]
def evaluator(F,Z,jac=False):
    powers=[]
    for i,p in enumerate(Z):
        n=max(m[i] for f in F for m in f)
        v=[P([1])]
        for _ in range(n):v.append(v[-1]*p)
        powers.append(v)
    def mono(m,c):
        p=P([c])
        for i,k in enumerate(m):
            if k:p*=powers[i][k]
        return p
    f=[sum((mono(m,c) for m,c in row.items()),P()) for row in F]
    if not jac:return f
    M=[]
    for row in F:
        cols=[]
        for i in range(7):
            col=P()
            for m,c in row.items():
                if m[i]:
                    mon=list(m);mon[i]-=1
                    col+=mono(mon,c*m[i])
            cols.append(col)
        M.append(cols)
    return f,M
def col(f,k):return Mat([[p[k]] for p in f])
def valmat(M,k):return Mat([[p[k] for p in r] for r in M])
def sup(poly,h):return ev([abs(x) for x in poly.coeffs()],h)
def envelope(F,M,j):
    # [t^j] of the absolute monomial envelope, with the angle fixed.
    M=[Q(int(x*10**9)+1,10**9) for x in M]
    M0=[P([x,1]) for x in M[:-1]]+[P([M[-1]])]
    return [p[j] for p in evaluator([{m:abs(c) for m,c in row.items()} for row in F],M0)]
def derive(A,B,x0,seed,n=11,m=6):
    # A, B are signed axis choices for the edge ((1-x) A,x B).
    F,G=polys(A,0,0,B)
    Z=[P([Q(i,10**11)]) for i in seed]
    for _ in range(3):
        ff0,J=evaluator(F,Z+[P([x0])],True)
        D=valmat(J,0).inv()*col(ff0,0)
        for i,z in enumerate(Z):z[0]=rnd(z[0]-D[i,0])
    u=P([x0,1])
    f,J=evaluator(F,Z+[u],True)
    MM=matgrid(valmat(J,0).inv())
    for k in range(1,n+1):
        er=col(equations(Z,A*(1-u),B*u),k)
        d=MM*er
        for i,z in enumerate(Z):z[k]=rnd(-d[i,0])
    f,J=evaluator(F,Z+[u],True)
    gp=guards(Z)
    nj=max(len(p) for r in J for p in r)
    Jm=[valmat(J,k) for k in range(nj)]
    pre=[MM]
    I=Mat([[int(i==j) for i in range(7)] for j in range(7)])
    for k in range(1,m+1):
        v=sum((pre[i]*Jm[k-i] for i in range(k)),Mat(7,7))
        pre.append(matgrid(-v*MM))
    ne=[max(abs(p[i]) for p in f) for i in range(max(map(len,f)))]
    er=[]
    for k in range(nj+m):
        v=sum((pre[i]*Jm[k-i] for i in range(max(0,k-nj+1),min(k,m)+1)),Mat(7,7))
        er.append(norm((I if k==0 else Mat(7,7))-v))
    cb=[norm(b) for b in pre]
    def check(h):
        NN=ev(cb,h)
        R=3*NN*ev(ne,h)
        if not R:R=Q(1,10**50)
        M=[sup(z,h)+R for z in Z]+[abs(x0)+h]
        H=2*NN*max(envelope(F,M,2))
        gain=ev(er,h)+R*H
        lower=[2*abs(p[0])-sup(p,h)-R*q for p,q in zip(gp,envelope(G,M,1))]
        if gp[-1][0]<=0:lower.append(Q(-1))
        return gain,R,min(lower)
    return check

def algebra():
    C=Context.get('G j U V b L c8 c6 X A B d f ta a g w6 w5 w3 z x y K T P'.split(),ordering='lex')
    G,j,U,V,b,L,c8,c6,X,A,B,d,f,ta,a,g,w6,w5,w3,z,x,y,K,T,P=C.gens()
    Y=b*b
    F,(o,o6,o5,o3),(s,v,h,r,_)=fs6([G,j,U,V,Y,L])
    p2=G+Y*V-L*U-2*Y
    p1=j+G-L*V-2*U
    p0=p2+Y*j-L*G-2*Y*V-U*U/2
    t=X**12-X**10-b*X**9+L*X**8+2*b*X**7+U*X**6+b*V*X**5+G*X**4+b*j*X**3+p2*X**2+b*p1*X+p0
    def co(p,i):
        out={}
        for m,val in p.to_dict().items():
            if m[8]==i:
                m=list(m);m[8]=0
                out[tuple(m)]=val
        return C.from_dict(out)
    assert [co(t*t,i) for i in (15,14,13,12,11,10,9,7,8,6,5,3)]==[
        -b*r,0,0,0,2*b*F[0],F[1],2*b*F[2],2*b*F[3],o,o6,b*o5,b*o3]
    # Laurent square-root identity (P as quotient and T as the half-difference / sqrt K)
    assert (z+K*P/2-K*K/8)**2-K*T*T+K*x==z*z+K*y-K*(
        y+T*T-z*P+K*(z-P*P)/4+K*K*P/8-K**3/64-x)
    # J45 reconstitution of p,v,k divided by half-difference leading coefficient
    D0,E0=-2,-2*b;R6=b*b+1;R5=-b;R3=-b*(b*b+2)
    assert U-R6-L*D0==s and b*V-R5-L*E0==b*v
    W=h+3*s+3*v
    assert b*j-R3-6*b*L-(2*E0+b)*s-(2*D0+1)*b*v==b*W
    an=h+3*s-v;bn=h-s+3*v
    assert -4*v+W==an and -4*s+W==bn
    hh=b*(2+A+B+2*A*B)
    guard=lambda u,v:hh-A*v-b*B*u+2*u*v
    assert guard(-1-A,-b-b*B)==b*(4+4*A+4*B+6*A*B)
    assert guard(1,b)==b*(4+2*A*B)
    assert 4*s*v+an*s+bn*v+an*bn==12*s*v+h*W
    assert ff([G,j,U,V,Y,L],[c8,c6,0,0])[4:]==[
      2*v*(o6+c6)-an*(o+c8),s*o5-v*(o6+c6)+2*(s-v)*(o+c8),
      s*o3-h*(o6+c6)-2*(h+3*s)*(o+c8)]
    # Exact zero-layer readout.
    chi=ta-A*f-B*d+2*A*B
    F0=3*A*B-2*f*A-2*d*B+2*ta
    assert chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)==2*F0+2*d*f-3*ta
    assert chi-A*g-B*a+2*a*g==ta+2*a*g-(f+g)*A-(d+a)*B+2*A*B
    assert 2*chi-A*B==F0
    assert 2*x*x*(z*chi-w3)-(z*A-w6)*(z*B-w5)==z*(4*x*x-z)*A*B+z*(w5-2*x*x*f)*A+z*(w6-2*x*x*d)*B+2*x*x*(z*ta-w3)-w6*w5
    print('Laurent identity, twelve low rows, J45 guard numerators and true singular-layer readout checked.')
    if '--cross' in sys.argv:
        import a_joint_certificate as src
        ls=src.build()
        args=[C.constant(0) for _ in src.ctx.gens()]
        args[:6]=[j,U,V,L,G,b]
        def lift(row):
            # symbolic transfer without assuming a map between different flint contexts
            assert all(not any(m[6:]) for m in row.monoms())
            v=C.constant(0)
            for m,v0 in row.to_dict().items():
                w=C.constant(v0)
                for i,k in enumerate(m[:6]):w*=args[i]**k
                v+=w
            return v
        L0=[lift(t) for t in ls[:7]]
        expected=ff([G,j,U,V,Y,L],[0,0,0,0])
        assert L0==[2*expected[0],expected[1],2*expected[2],2*expected[3],*expected[4:]]
        kk,uu,ww,ll,gg,bb,aa=src.ctx.gens()[:7]
        v0=ww+1+2*ll;s0=uu-bb*bb-1+2*ll
        h0=kk+bb*bb+2-6*ll
        arg=list(src.ctx.gens())
        arg[:7]=[src.one,s0,bb*v0,src.one-ll,gg,bb,src.one]
        arg[7:34]=[src.zero]*27
        arg[34]=bb*(-2*kk+2*ww+2*uu-4*ll)
        def slopes(i):return [row.derivative(i).compose(*arg) for row in src.ee[4:]]
        assert slopes(27)==[bb*(v0-3*s0-h0),4*bb*(s0-v0),-4*bb*(h0+3*s0)]
        assert slopes(25)==[2*bb*v0,-2*bb*v0,-2*bb*h0]
        assert all(not row.derivative(j) for row in src.ee[:4] for j in (25,27))
        print('Cross: full upstream seven small-K equations and both R8,R6 slopes agree.')

SEEDS="""1 1 8192 6017 7329785778 -541239349939 -46188856331 11001463986 15106095474 81941112639 254950876538
1 1 1087 1223 -20474951595 123801845749 34981881228 -83893203711 11853780802 66141113632 -212758265416
1 1 15296 5443 7357334636 -542238095145 -46212615429 10997935225 15109933049 81961423761 265104235378
-1 1 8192 6385 -27524492211 -114854122061 15719796473 -122996459670 -15577341498 34504294504 -224970522587
-1 1 903 8192 -27521643367 -114847691343 15719058569 -122990635497 -15576918333 34504368547 -214832502952
-1 1 15480 5137 -27530370441 -114864701031 15721201679 -123006954720 -15578024720 34504016670 -237759316274
1 -1 8192 8192 -20995494222 132305652512 32826432905 -78532598502 12803173212 65556077112 -200241756101
-1 -1 8192 4705 53546668540 -5074369369 12662151371 -110600127784 18637983466 72111664298 -169614059611
-1 -1 1743 6555 51043032258 -4347257645 12477854610 -108491747320 18223518173 71724540572 -161326362044
-1 -1 14640 3037 60598316823 -6739249765 13069555760 -116117717393 19733130816 72942984218 -180317495263"""
def run():
    algebra()
    intervals={(s,t):[] for s in (-1,1) for t in (-1,1)}
    D=16384
    for line in SEEDS.splitlines():
        s,t,a,h,*seed=map(int,line.split())
        assert len(seed)==7 and h>0 and 0<=a<=D
        gain,R,m=derive(s,t,Q(a,D),seed)(Q(h,D))
        assert gain<Q(2,5) and R<Q(1,1000) and m>0
        intervals[s,t].append((a-h,a+h))
        print('Edge',s,t,'x*16384 in',a-h,a+h,
              'gain*1e6 <',int(gain*10**6)+1,'R*1e12 <',int(R*10**12)+1,
              'guard*1e9 >=',int(m*10**9),flush=True)
    for signs,parts in intervals.items():
        top=0
        for l,r in sorted(parts):
            assert l<=top
            top=max(top,r)
        assert top>=D
    print('All 4 signed edges, 10 closed intervals. No angular gaps, strict guards and invertible derivative.')
if __name__=='__main__':run()
