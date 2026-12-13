"""J45. Four transverse marked folds plus independent regular A/B/C protection.
Offline: python-flint==0.9.0; --cross additionally checks pinned upstream raw maps."""
import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
def amap():
    names='A B chi d f t6 t5 t3 a b omega alpha v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r12 r8'.split()
    ctx=CT.get(names+['X'],ordering='lex')
    A,B,chi,d,f,t6,t5,t3,a,b,omega,alpha,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r12,r8,X=ctx.gens()
    C=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    M=(T+omega*C)*e+alpha*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
    N=q*T+j*C+n4*X**4+n2*X**2+n1*X
    Y=M**2-N**2+r12*T+r8*C
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    hl=chi-A*b-B*a+2*a*b
    rx=CT.get(names,ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    F=[coeff(Y,i) for i in tags]
    guards=[coeff(g) for g in (hp,hl,q,b)]
    return F,guards
def bcmap(key):
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    if key=='B':
        U+=s[21]
        Y=C*(M*M-U*U)+V*(M+U)+s[26]*C
    else:
        assert key=='C'
        Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]

def cross(key,v,D):
    F=forms[key][0]
    # Evaluate upstream ordered charts without any elimination formula.
    def raw(u):
        if key=='A':
            a=[ao.QQ(int(z.p),int(z.q)) for z in u]+[ao.QQ(0)]*4
            return [Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
        a=u+[Q(0)]*4
        return old.b_output(a) if key=='B' else old.output(a,-1)
    y=raw(v)
    assert len(y)==33 and y[32]==1 and y[31]==0
    assert [y[i] for i in tags]==[g(*v) for g in F]
    for i in range(27):
        ans=[Q(0)]*27
        for j,r in ((1,45),(2,-9),(3,1)):
            p=v[:];q=v[:]
            p[i]+=j;q[i]-=j
            yp=raw(p);ym=raw(q)
            ans=[oldval+r*(yp[l]-ym[l]) for oldval,l in zip(ans,tags)]
        assert all(a==60*D[l,i] for l,a in enumerate(ans))

if '--cross' in sys.argv:
    import a_orientation as ao
    import tail_signs as old



from flint import arb as R, arb_poly as Poly, arb_mat as MatR, ctx
from itertools import combinations
ctx.prec=768
def packed(g):
    return [(R(co),[j for j,a in enumerate(e) for _ in range(a)]) for e,co in g.to_dict().items()]
def eva(g,u):
    y=R(0)
    for c,mon in g:
        t=c
        for a in mon:t=t*u[a]
        y+=t
    return y
def col(v):return MatR([[x] for x in v])
def vec(a):return [x[0] for x in a.tolist()]
def box(v,r):return [R(t.mid().fmpq(),r) for t in v]
def norm(a):return max(sum(abs(t) for t in row).upper() for row in a.tolist())
def inv(a):
    b=a.inv()
    assert all(x.is_finite() for row in b.tolist() for x in row)
    return b
def cert(f,seed,r,steps,label):
    # No validity assumption on these seed refinements.
    u=[R(t) for t in seed]
    for _ in range(steps):
        V,J=f(u)
        u=[t.mid() for t in vec(col(u)-inv(J)*V)]
    B=box(u,r)
    V,J=f(u)
    eta=inv(J)
    E=f(B)[1]
    assert norm(eta*V)<r/4
    assert norm(eta*(E-J))<R(1)/8
    # Use the exact midpoint preconditioner, not a set-valued matrix.
    M=MatR([[t.mid() for t in row] for row in eta.tolist()])
    I=MatR([[int(i==j) for j in range(len(u))] for i in range(len(u))])
    assert norm(M*V)<r/4 and norm(I-M*E)<R(1)/4
    if len(u)==27:assert norm(M)*Q(1,10**55)<r/4
    print(label,'dimension',len(u),'radius 1e-'+str(len(str(r.q))-1),'movement < 1/4 radius, contraction < 1/4')
    return B
def schur(J):
    A=J.tolist()
    T=MatR([r[1:] for r in A[1:]])
    G=inv(T)
    I=MatR([[int(i==j) for j in range(len(A)-1)] for i in range(len(A)-1)])
    assert norm(G*T-I)<R(1)/4
    v=col([r[0] for r in A[1:]])
    u=MatR([A[0][1:]])
    return A[0][0]-(u*G*v)[0,0],[R(1)]+vec(-G*v),[R(1)]+(-u*G).tolist()[0]

forms={k:amap() if k=='A' else bcmap(k) for k in 'ABC'}
fs={k:[packed(g) for g in f] for k,(f,_) in forms.items()}
gs={k:[packed(g) for g in guards] for k,(_,guards) in forms.items()}
D={k:[[g.derivative(i) for i in range(27)] for g in f] for k,(f,_) in forms.items()}
Ds={k:[[packed(h) for h in row] for row in d] for k,d in D.items()}
H={k:[[[packed(h.derivative(j)) for h in row] for row in D[k]]
      for j in [10,11,13,16]] for k in 'BC'}
def ev(k,u):return col([eva(g,u) for g in fs[k]])
def mat(d,u):return MatR([[eva(h,u) for h in row] for row in d])
def jac(k,u):return mat(Ds[k],u)
def check(k,u,y,label):
    assert all(z[0].contains(0) for z in (ev(k,u)-y).tolist())
    assert all(abs(eva(h,u))>0 for h in gs[k])
    if '--cross' in sys.argv:
        v=[Q(t.mid().fmpq()) for t in u]
        cross(k,v,Mat([[h(*v) for h in row] for row in D[k]]))
    print(label,'guards OK')
# Symbolic common A lift in the four variables, cleared denominators.
def lift_identity():
    r,s,t,m,x=CT.get(['r','s','t','m','x'],ordering='lex').gens()
    L=x**4+x**2-x+2; C=L**2; U=C+x**4+4*x**2+5*x+2
    M=x**12+4*x**10+2*x**9-x**8+2*x**7+r*x**6+s*x**5+2*x**4+t*x**3-x**2+2*x+m
    P=L*M; N=L*U
    p=-r-9; v=43-s; k=6-t-6*r; z=2*p*v
    A=z+p*k; B=-7*z+v*k
    chi=-6*z**2+3*z*(A-B)+2*A*B
    H=z**2*x**8+A*z*x**6+B*z*x**5+chi*x**3
    T=z**2*(N-29*x**4-23*x**2+4*x-12)-10*H
    W=10*k-z
    V=k*z**2*P-(k*T+W*H)*(x**4+2*x**2+4*x)+(k+W)*T
    assert {e[-1] for e in V.monoms()}<={8,6,5,4,3,2,1,0}
    assert {e[-1] for e in (T-z*z*(x**12+3*x**10-3*x**9-6*x**7)).monoms()}<={6,5,3}
    print('Four-variable A lift checked after clearing denominators.')
lift_identity()
X=Poly([0,1]);L=X**4+X**2-X+2;C=L**2;U=C+X**4+4*X**2+5*X+2
def polynomial(v):
    r,s,t,z=v
    return X**12+4*X**10+2*X**9-X**8+2*X**7+r*X**6+s*X**5+2*X**4+t*X**3-X**2+2*X+z
def sources(v):
    M=polynomial(v)
    c=[C[i] for i in (6,5,4,3,2,1,0)]+[M[i] for i in (10,9,8,6,5,4,3,2,1,0)]
    Z=[('B',c+list(map(R,[s, s,4*s,5*s,2*s]+[0]*5))) for s in [1,-1]]
    return Z+[('C',c+list(map(R,[1,1,4,5,-4,-4,-16,-20,-4,0])))]
# Remainders X^i mod U for i<=18. U is monic, independent of the four unknowns.
red=[[R(int(i==j)) for j in range(8)] for i in range(8)]
for i in range(8,19):
    red.append([-sum(U[j]*red[i-8+j][a] for j in range(8)) for a in range(8)])
def bez(M):
    return MatR([[sum(M[i]*red[i+j][a] for i in range(13)) for j in range(7)] for a in range(1,8)])
dT=[bez(X**j) for j in [6,5,3,0]]
def system(v):
    J=bez(polynomial(v))
    d,r,l=schur(J)
    res=[d];der=[[ (col(l).transpose()*E*col(r))[0,0] for E in dT ]]
    for k,u in sources(v):
        d,r,l=schur(jac(k,u));res.append(d)
        der.append([(col(l).transpose()*mat(E,u)*col(r))[0,0] for E in H[k]])
    return col(res),MatR(der)

root=cert(system,[Q(z,10**12) for z in (-2008677556479,-2337497884137,-5375972626368,13487092756107)],
          Q(1,10**75),5,'fourfold')
lead=[-20086776,-23374979,-53759726,134870928]
assert all(abs(t-Q(b,10**7))<Q(1,10**7) for t,b in zip(root,lead))
M=polynomial(root);Y=C*(M*M-U*U)
target=col([Y[i] for i in tags])
r,s,t,_=root
p=-r-9;v=43-s;k0=6-t-6*r
assert abs(p)>1 and abs(v)>1 and abs(k0)>1
A=1+k0/(2*v);B=-7+k0/(2*p);chi=-6+3*A-3*B+2*A*B;omega=10-2*p*v/k0
P=L*M; N=L*U; T=(N-sum(N[i]*X**i for i in [4,2,1,0]))-10*(X**8+A*X**6+B*X**5+chi*X**3)
V=P-(T+omega*(X**8+A*X**6+B*X**5+chi*X**3))*(X**4+2*X**2+4*X)+(1+omega)*T
A0=list(map(R,[A,B,chi,3,-3,T[6],T[5],T[3],2,4,omega,-1-omega]+
             [V[i] for i in (8,6,5,4,3,2,1,0)]+[1,10,29,23,-4,-24,-240]))
assert abs(chi+A-B-2)>0
folds=[('A',A0)]+sources(root)
normals=[]
def sign(t):
    assert abs(t)>0
    return int(t>0)-int(t<0)
for (k,u),sig in zip(folds,[1,-1,1,-1]):
    check(k,u,target,k+' fold')
    d,r,l=schur(jac(k,u));assert d.contains(0)
    val=ev(k,u)
    def h(t):return ev(k,[a+t*b for a,b in zip(u,r)])
    d2=sum((w*(h(i)+h(-i)-2*val) for i,w in [(1,270),(2,-27),(3,2)]),0*val)
    hess=(col(l).transpose()*d2)[0,0]/180
    assert sign(hess)==sig
    h0=int(hess.mid().fmpq())
    assert 0<(hess-h0)*sig<1
    print('Hessian sign',sig,'integer part',h0)
    normals.append(l)
sigs=[]
for I in combinations(range(5),4):
    n=MatR([[l[i] for i in I] for l in normals]).det()
    sigs.append(sign(n))
assert sigs==[1,-1,1,-1,-1]
print('All five four-slice minors nonzero:',sigs)

oriented=MatR([[s*l[i] for i in [0,1,2,4]] for l,s in zip(normals,[1,-1,1,-1])])
coeff=inv(oriented).tolist()[3]
assert all(abs(z-Q(i,1000))<Q(1,1000) for z,i in zip(coeff,[-530,-4289,-4589,-830]))
print('Y8 cap: four strictly negative inverse entries.')
def sqroot(high,n):
    h=[R(1)]
    for i in range(1,n+1):
        h.append((high[i]-sum(h[j]*h[i-j] for j in range(1,i)))/2)
    return h
S=sqroot([Y[i] for i in range(32,15,-1)],16)
tau=Y[15]-sum(S[i]*S[17-i] for i in range(1,17))
G=S[3]*(S[5]-3*S[2]*S[3]/4)*(-2*sqroot(S,9)[9])*tau
print('Exterior guard nonzero',abs(G)>0)
assert abs(G)>0

# Independent anchors in all three charts; entries scaled by 10^11.
seeds={
  'A':[157253359819,-1065965750703,-304197229488,300122873876,-261811551884,567885143172,8919937972838,1748668100327,199877126124,361811551884,1716025549450,-1815902524595,-4886314878954,44162339003943,167900095410962,14816405914708,30964740675898,980797282044,-979098584493,2880835698611,107567407371,1002336941906,2681504755913,2594956994167,-515964232566,-2303506953145,-21554381083154],
  'B':[189649994313,-211875667110,440664214206,-134827135326,506298324174,-234186526506,228771608991,405175002843,205937833555,-59580391600,-167510367750,-319780786698,-100429305164,-531228071786,-45931102039,442811145243,1936998238225,81631196879,431864764589,678930340036,-96087835422,-307602120907,-2107779859057,-7231440253374,-749740842037,-1678901928007,-1258460567240],
  'C':[204710513449,-198495470942,494165307701,-228085903084,475552339941,-414873915719,397884067296,397644743276,199247735471,-101709958786,-162466634927,-179596857405,225836482791,-543993480209,-177898521636,49694881555,1335492505518,101177334785,129122197974,348198178552,331288185842,1063588537326,-9756352501223,-12614612120115,-558653917269,-8750097601554,-725259208696],
}
for k,s in seeds.items():
    def solve(u):return ev(k,u)-target,jac(k,u)
    u=cert(solve,[Q(t,10**11) for t in s],Q(1,10**36),5,k+' protector')
    check(k,u,target,k+' protector')
    # Different from all marked folds, also after half-difference reversal.
    for k1,v in folds:
        if k1==k:assert abs(u[0]-v[0])>Q(1,100)
if '--cross' in sys.argv:print('Cross: 7 rational midpoint outputs and 189 derivative columns OK.')
print('All four marked losing sides coexist locally; independent A/B/C regular protection. No global decision.')
