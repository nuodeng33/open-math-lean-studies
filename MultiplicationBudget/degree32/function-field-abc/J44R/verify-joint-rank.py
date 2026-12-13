"""J44R. Common B/C linearization, rank closures and square completion.
Use python-flint 0.9.0 and adjacent J44V/verify-saddle.py.
"""
from pathlib import Path
from hashlib import sha256
from math import comb
import runpy,sys
from flint import fmpq as Q, fmpq_poly as Pol, fmpq_mpoly_ctx as Ctx
if not __debug__:raise RuntimeError("enable assertions")
dir0=Path(__file__).resolve().parent.parent
src=next(dir0/d/'verify-saddle.py' for d in ['J44V','publishJ44V'] if (dir0/d/'verify-saddle.py').is_file())
assert sha256(src.read_bytes().replace(b'\r\n',b'\n').rstrip()+b'\n').hexdigest()=='844fe10a1b107c30d5652a9b4522cf38fbbaba521cdfe4c5276482aecbf1e71f'
jv=runpy.run_path(str(src))
res,calc,eps,X,O=[jv[k] for k in ['res','calc','eps','X','O']]
if '--cross' in sys.argv:import tail_signs as old
from flint import fmpq_mat as Mat
Z=0*X; bare=lambda f:f-f[0]
def pi(F,D):
    return sum((F[j]-D[j]*F[8])*X**j for j in (6,5,3))
def cols(D,P,L):
    return [P*P,P*D*D,P*D*X**2,P*D*X,P*D]+[P*L*X**a for a in (4,2,1)]+[P*X**a for a in (4,2,1,0)]+[D,D*D,D*X**2,D*X]+[L*X**a for a in (4,2,1)]
def read(Y,D,P,L,h):
    # Only two independent consistency rows in the given high normal form.
    A,B,chi=D[6],D[5],D[3]
    C=cols(D,P,L); rows=[j for j in range(3,29) if j not in (4,23,25,26,27,28)]
    rows += [28]
    # 3..24 except 4,23 gives 20, then add 28 and remove 2 free constraints.
    assert len(rows)==21
    M=Mat([[f[i] for f in C] for i in rows])
    assert M.rank()==19
    T=Y-D*P**2
    a=res(Y,P**2)/h
    F=Y//P-D*P-a*D**2
    assert F.degree()<=12 and F[11]==0
    ga=F[12];F-=ga*P
    e=F[10]*X**2+F[9]*X
    F-=D*e
    assert F[7]==res(Y*(L+c),P**2)
    r=res(Y,P)/h
    G=(Y-r*D**2)%P;assert G.degree()<=10
    assert G[7]-A*G[9]-B*G[10]==res(Y*(L+c),P)
    aug=Mat([[f[i] for f in C+[T]] for i in range(3,33) if i!=4])
    assert (aug.rank()==19)==(F[7]==G[7]-A*G[9]-B*G[10]==0)
    if aug.rank()!=19:return None
    v=(M.transpose()*M).solve(M.transpose()*Mat([[T[j]] for j in rows]))
    assert T-sum(v[t,0]*C[t] for t in range(19))==eps(T-sum(v[t,0]*C[t] for t in range(19)))
    def poly(start,js):return sum(v[start+j,0]*X**deg for j,deg in enumerate(js))
    assert v[0,0]==ga and v[1,0]==a and poly(2,[2,1])==e and v[13,0]==r
    return ga,a,e,poly(5,[4,2,1]),poly(8,[4,2,1,0]),r,poly(14,[2,1]),poly(16,[4,2,1])
def cross(Y,D,M,U,V,be,lo,typ):
    if '--cross' not in sys.argv:return
    args=[D[j] for j in [6,5,4,3,2,1,0]]+[M[j] for j in [10,9,8,6,5,4,3,2,1,0]]+[U[8]]+[(U-U[8]*D)[j] for j in [4,2,1]]
    if typ=='B':args+=[(U-U[8]*D)[0]]
    else:args+=[V[8]]
    args+=[(V-V[8]*D)[j] for j in [4,2,1,0]]+[be]+[lo[j] for j in [4,2,1,0]]
    assert Y==Pol(old.b_output(args) if typ=='B' else old.output(args,-1))
for i in range(16):
    A=Q(1,2);B=Q(-1,3);k=Q(1-i,4);l=Q(5-i,6);c=Q(2*i-3,5)
    L=X**4+k*X**2+l*X;J=L+c;h=Q(3-i*2,2)
    chi=h+A*l+B*k-2*k*l
    H=X**8+A*X**6+B*X**5+chi*X**3+Q(i,7)*X**4-X**2/3+5*X/4
    W=(i%4)*(X**4/3+Q(i,7)*X**2-2*X)
    v=Q(3-i,2)*L+X**2/4-3*X/7
    P=H*J+v; D=H+W
    H0=H+W/3
    ga=Q(1-i,4); al=Q(i%3-1,5); z=Q(i%5-2,3)
    e=(i%6)*(X**2/7-3*X/2);E=e+z*L
    tau=Q(i+2,5);be=Q(2*i-11,3)
    d=Q(i-1,7);g=D+ga;T=P+d;Tp=T+al*D+E+tau
    V=Q(i-4,7)*L-X**2+X/3+Q(1,5);lo=L-X+2
    Y=g*T*Tp+V*T+be*g+lo
    cross(Y,g,(T+Tp)/2,(T-Tp)/2,V,be,lo,'B')
    assert calc(Y,A,B,c)==(H0,L,J,h,al)
    G,a,ep,xx,j,ra,rp,zz=read(Y,D,P,L,h)
    assert (G,a,ep,xx,ra,rp,zz)==(ga+z,al,e,z*W,d*al,d*e,d*z*W)
    assert D*L==P-c*D+W*L+c*W-v
    kap=Q(i-6,5)
    # C: choose zero constant in half-difference modulo D, matching tail_signs.
    U=-(al*g+E)/2;M=P-U
    Y=g*(M*M-U*U+kap*D+V)+be*P+lo
    cV=kap*D+V-be*al/2
    cross(Y,g,M,U,cV,be,lo-be*E/2,'C')
    assert calc(Y,A,B,c)==(H0,L,J,h,al)
    G,a,ep,xx,j,ra,rp,zz=read(Y,D,P,L,h)
    assert (G,a,ep,xx,ra,rp,zz)==(ga+z,al,e,z*W,kap,V-V[4]*L-V[0],V[4]*W)
    assert bare(j)==(G-z)*(ep+z*L)+z*(c*W-v)
    K=al*al/4;N=al*E/4;Qv=pi(E**2/4,g)
    assert K*Qv==pi(N**2,g)
    bM=pi(M%g,g)
    assert bM==-pi(W*L,g)
    J0=(Y-be*bM)//g-(M*M-K*g*g-2*g*N-Qv)
    assert J0-J0[8]*g==eps(J0-J0[8]*g)
    assert (Y-be*bM)%g==eps((Y-be*bM)%g)
    # Vary all lower slots, with the two tests independent.
    Y+=sum(Q(i*j+1,17)*X**j for j in range(19))
    for j in (19,7):
        if j==19:
            assert res(Y*J,P**2)==res(Y*J,(H0*J)**2)+res(L*W*W,H0)/3
        read(Y,D,P,L,h)
        f=h*0+(res(Y*J,P**2) if j==19 else res(Y*J,P))
        Y-=f*X**j
    assert read(Y,D,P,L,h) is not None
print('Common 19-column rank, both independent consistency rows, B/C readout and square identities passed (16 flags).')
if '--cross' in sys.argv:print('Original B + C outputs: all 33 coefficients in 32 exact checks matched.')
# Unspecialized square chart on all three projective escaping directions.
ctx=Ctx.get('A B chi z x y t f g j a'.split(),ordering='lex')
A,B,chi,z,x,y,t,f,g,j,a=ctx.gens();one=ctx.constant(1)
def sq(z,x,y,C):return (2*z*x-A*z*z,2*z*y-B*z*z,2*x*y-C*z*z)
f0,g0,j0=sq(z,x,y,chi)
assert (2*chi-A*B)*z**4+(2*j0-B*f0-A*g0)*z**2-f0*g0==0
# Uhat=t U, q=t a. Mod t^3 gives the output at t=0.
for zh,xh,yh,ch,targets in [
    (t*t*f/2,one,t*t*j/2,chi,(f,0,j)),
    (t*t*g/2,t*t*j/2,one,chi,(0,g,j)),
    (one,(A+t*t*f)/2,(B+t*t*g)/2,(A+t*t*f)*(B+t*t*g)/2-t*t*j,(f,g,j))]:
    for got,b in zip(sq(zh,xh,yh,ch),targets):
        assert (got-t*t*b)%(t**3)==0
print('Unspecialized: quadratic for finite square data and each of three real escaping lifts passed.')
