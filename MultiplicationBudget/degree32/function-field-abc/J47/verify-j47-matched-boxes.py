"""J47. Matched weighted boxes for joint A/B/C protection and sharp infinity switching."""
import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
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


Brow=[1,1,1,0,1,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2,-2,-2]
Bcol=[2,2,2,2,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,-1]
Crow=[0,0,0,0,0,0,0,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2]
Ccol=[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,0,0,0,0,0]
for key,row,col,idx in [('B',Brow,Bcol,[14,15,21]),('C',Crow,Ccol,[14,15,21,22,23,24,25,25])]:
 idx=[k for k in range(27) for _ in range(max(idx.count(k),1-col[k]))]
 f,_=bcmap(key)
 J=[[g.derivative(j) for j in range(27)] for g in f]
 H=[]
 for i,rr in enumerate(J):
    ar=[]
    for j,h in enumerate(rr):
        D=row[i]+col[j]
        terms={}
        for v,c in h.to_dict().items():
            k=sum(v[a] for a in idx)
            assert k<=D
            if k==D:terms[v]=c
        ar.append(h.context().from_dict(terms))
    H.append(ar)
 assert sum(row)+sum(col)==(13 if key=='B' else 10)
 assert min(row)==-2 and min(col)==(-1 if key=='B' else 0)
 assert all(col[i]>0 for i in [0,1,3,7,8,17])
 print(key,'large-input weighted bound',sum(row)+sum(col))
 if key=='B':BH=H;BJ=J
 else:CH=H;CJ=J

I0=[tags.index(i) for i in (3,5,6,8,11,13,14,15,16,21,22,23,24,25,26)]
J0=[i for i in range(27) if any(BH[k][i] for k in I0)]
W=[[BH[i][j] for j in J0] for i in I0]
def rank(W):
    i=0
    while W and any(any(r) for r in W):
       ix=[(len(v),sum(bool(t[n]) for t in W)*sum(bool(x) for x in row),m,n) for m,row in enumerate(W) for n,v in enumerate(row) if v]
       _,_,m,n=min(ix)
       p=W.pop(m);q=p[n]
       W=[[q*u-row[n]*v if row[n] else u for j,(u,v) in enumerate(zip(row,p)) if j!=n] for row in W]
       i+=1
    return i

assert len(J0)==15 and rank(W)==13
print('B reweighted projection: rank 13 on 15 slow rows')
assert [1+v-int(k in I0) for k,v in enumerate(Brow)]==[1+v for v in Crow]

# A pair map, before the prefix equation is imposed.
Arow=[1]*6+[0,1]+[0]*8+[-1]*10
Acol=[0]*5+[1]*10+[-1]+[0]*6+[1,0,1,1]
assert len(Arow)==len(Acol)==26 and sum(Arow)+sum(Acol)==9
for i,r in enumerate(Arow,1):
    for j,c in enumerate(Acol):
        k=i-(j if j<15 else j-15)
        if j<15 and k in list(range(11))+[12]:assert r+c>=int(k in (1,2))
        if j>=15 and k in list(range(7))+[8]:assert r+c>=int(k==0)
print('T26 degree bound 9; scaled inverse weights checked.')

def topA():
    import functools
    ctx=CT.get("a b c d f q u v w m8 m6 m5 m4 m3 m0 x y z".split(),ordering='lex')
    a,b,c,d,f,q,u,v,w,m8,m6,m5,m4,m3,m0,x,y,z=ctx.gens()
    M=[m0,y,x,m3,m4,m5,m6,2*a*f+2*b*d-6*a*b,m8,f,d,0,1]
    U=[q*c*c+z,2*q*b*c+w,q*(b*b+2*a*c)+v,2*q*a*b,q*(a*a+2*c)+u,2*q*b,2*q*a,0,q]
    zero=0*x
    Arow=[1]*6+[0,1]+[0]*8+[-1]*10
    Acol=[0]*5+[1]*10+[-1]+[0]*6+[1,0,1,1]
    def term(i,j):
        k=i-(j if j<15 else j-15)
        P=M if j<15 else U
        f=P[k] if 0<=k<len(P) else zero
        e=Arow[i-1]+Acol[j]
        terms={}
        for seq,bv in (zero+f).to_dict().items():
            w=sum(seq[-3:])
            assert w<=e
            if w==e:terms[seq]=bv
        h=ctx.from_dict(terms)
        return h if j<15 else -h
    matrix=[[term(i,j) for j in range(26)] for i in range(1,27)]
    @functools.cache
    def det(I,J):
        if not I:return 1+zero
        i=min(I,key=lambda i:sum(bool(matrix[i][j]) for j in J))
        m=I.index(i)
        T=zero
        for n,j in enumerate(J):
            g=matrix[i][j]
            if g:T+=(-1)**(m+n)*g*det(I[:m]+I[m+1:],J[:n]+J[n+1:])
        return T
    h=det(tuple(range(26)),tuple(range(26)))
    assert h==-2*q*q*z**7*(q*x-(d-3*a)*z)*(q*y-(f-3*b)*z)
    print('T26 leading determinant: three lines, multiplicities 7,1,1.')
topA()

import math
from flint import fmpq_poly as Poly
def lead(t):
    a,b,c,d,f,q,u,v,w,m8,m6,m5,m4,m3,m0=t
    flags=[2*a,2*b,a*a+2*c,2*a*b,b*b+2*a*c,2*b*c,c*c,d,f,m8,m6,m5,m4,m3]
    def run(x,y,z,sg):
        return flags+[x,y,m0]+([sg*q,sg*u,sg*v,sg*w,sg*z]+[0]*5 if sg else [q,u,v,w,-2*q*z,-2*u*z,-2*v*z,-2*w*z,-z*z,0])
    return run
def lines(t):
    a,b,c,d,f,q=t[:6]
    return [lambda s:(s,1,0),lambda s:(d-3*a,s,q),lambda s:(s,f-3*b,q)]
def roots(p):
    g=Poly(p)
    q=g.derivative()
    ends=[p,q]
    while True:
        r=-(g%q)
        if not r:break
        ends.append(r);g,q=q,r
    def v(g,t):
        return int(g.leading_coefficient()*t**g.degree()>0)
    def flips(t):
        return sum(v(a,t)!=v(b,t) for a,b in zip(ends,ends[1:]))
    return flips(-1)-flips(1)
def matrices(M):
    return [[(j,h) for j,h in enumerate(row) if h] for row in M]
sC=matrices(CH);sB=matrices(BJ)
def det(M,s):
    A=Mat(27,27)
    for i,r in enumerate(M):
        for j,g in r:A[i,j]=g(*s)
    return A.det()
def cb_top(t,sg,x,y,z):
    f=lead(t)
    if not sg:return det(sC,f(x,y,z,0))
    return sum((-1)**(11-k)*math.comb(11,k)*det(sB,f(x*k,y*k,z*k,sg)) for k in range(12))/math.factorial(11)
def curve(t,sg,line):
    d=11 if sg else 10
    v=range(-5,d-4)
    V=Mat([[k**i for i in range(d+1)] for k in v]).inv()
    u=Mat([[cb_top(t,sg,*line(k))] for k in v])
    return Poly([r[0] for r in (V*u).tolist()])
t0=[1,-1,2,4,2,1,1,4,5,-1,1,0,2,3,5]
t1=[1,-4,-2,-4,4,4,-2,-2,3,2,-2,4,-2,-1,3]

def guards(t):
    a,b,c,d,f,q,u,v,w,m8,m6,m5,m4,m3,m0=map(Q,t)
    X=Poly([0,1]);L=X**4+a*X**2+b*X+c
    M=X**12+d*X**10+f*X**9+(2*a*f+2*b*d-6*a*b)*X**7+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+m0
    U=q*L**2+u*X**4+v*X**2+w*X
    P=L*M;N=L*U
    j=N[8];D=N[10]/q;F=N[9]/q
    l=P[14]-D;r=P[13]-F
    T=P[11]-l*F-r*D
    D0=D-l;E0=F-r;K=T-l*E0-r*D0
    alpha=P[12]-l*D
    R6=P[10]-r*F-alpha*D
    R5=P[9]-l*T-alpha*F
    R3=P[7]-l*R5-r*R6-alpha*T
    p=N[6]-q*R6-j*D0
    v=N[5]-q*R5-j*E0
    k=N[3]-q*R3-j*K-(2*E0-F)*p-(2*D0-D)*v
    assert q*b*(d-3*a)*(f-3*b)*p*v*k*r
    A=D0+k/(2*v);B=E0+k/(2*p)
    chi=T-A*F-B*D+2*A*B
    hp=chi-A*(F-B)-B*(D-A)+2*(D-A)*(F-B)
    hl=chi-A*r-B*l+2*l*r
    ld=chi-A*b-B*a+2*a*b
    assert hp*hl*ld
    print('A and B/C guards OK',p,v,k,hp,hl,ld)

def total(t,sg):
    d=11 if sg else 10
    mons=[(i,l-i) for l in range(d+1) for i in range(l+1)]
    vals=[(i-4,j-4) for i,j in mons]
    V=Mat([[x**i*y**j for i,j in mons] for x,y in vals])
    T=Mat([[cb_top(t,sg,x,y,1)] for x,y in vals])
    b=[m[0] for m in V.solve(T).tolist()]
    assert all(q.q==1 for q in b)
    g=math.gcd(*map(int,b))
    return [int(x)//g for x in b]

from flint import arb as AR,arb_mat as AM,ctx as cx
cx.prec=256
def check_pair(forms,excluded,m,n):
    def val(p,x,z,i=0,j=0):
        return sum((k*(s if i else 1)*(t if j else 1)*x**(s-i)*z**(t-j)
                    for (s,t),k in p.items() if s>=i and t>=j),AR(0))
    def jac(x,z):
        return AM([[val(p,x,z,1,0),val(p,x,z,0,1)] for p in forms])
    def norm(M):return max(sum(abs(x) for x in r).upper() for r in M.tolist())
    h=Q(1,10**17)
    d=[AR(Q(i,10**25)) for i in (m,n)]
    x,z=[AR(v.mid().fmpq()) for v in d]
    X=AR(x.mid().fmpq(),h);Z=AR(z.mid().fmpq(),h)
    G=AM([[v.mid() for v in line] for line in jac(x,z).inv().tolist()])
    V=AM([[val(p,x,z)] for p in forms])
    assert norm(G*V)<h/4
    assert norm(AM([[1,0],[0,1]])-G*jac(X,Z))<AR(1)/4
    assert abs(val(excluded,X,Z))>0 and abs(Z*(X-Z)*(1-5*Z))>0
    print('Pair contraction: centre/10^25',m,n,'radius 1e-17; other two regular.')
def bivariate(b,d):
    return {(i,d-l):k for (i,l),k in zip([(i,l) for l in range(d+1) for i in range(l+1)],b) if k}
def dehom(b,d,line):
    X=Poly([0,1])
    a,c,z=line(X)
    return sum((h*a**i*c**(l-i)*z**(d-l) for h,(i,l) in zip(b,[(i,l) for l in range(d+1) for i in range(l+1)]) if h),Poly([0]))
guards(t0);guards(t1)
sgs=(1,-1,0)
S=[total(t0,s) for s in sgs]
print('Primitive support', [sum(bool(v) for v in b) for b in S])
for i,line in enumerate(lines(t0)):
    p,q,c=[dehom(b,d,line) for b,d in zip(S,[11,11,10])]
    assert [r.degree() for r in [p,q,c]]==[11,11,10]
    assert p.gcd(c).degree()==q.gcd(c).degree()==0
    assert c.gcd(c.derivative()).degree()==0 and roots(c)==4
    if i==1:
        assert all(r(5) and r.gcd(r.derivative()).degree()==0 for r in (p,q,c))
        assert p.gcd(q).degree()==0 and roots(p)==5 and roots(q)==3
    print('t0 line',i,'C real roots',roots(c),'B+ and B- each coprime to C.')
bp,bm,cc=[bivariate(b,d) for b,d in zip(S,[11,11,10])]
check_pair([bp,cc],bm,-5872652100602170862087896,22191498940506349745662358)
check_pair([bm,cc],bp,-5838137234113311975331033,22089956255730168470595258)
check_pair([bp,bm],cc,-153638212711438696351827869,-185189026354769568632438213)
for line in lines(t1):
    c=curve(t1,0,line)
    assert c.degree()==10 and c.gcd(c.derivative()).degree()==0 and roots(c)==0
    print('t1 line: exact Sturm count zero.')
assert cb_top(t1,0,-1,1,0)*cb_top(t1,0,-1,1,8)<0
assert all(cb_top(t1,sg,1,0,0) for sg in (1,-1))
print('t1: A/C jointly suffice outside a ball, no singleton does.')
if '--cross' in sys.argv:
    import runpy,hashlib
    name='verify-j46-three-swings.py'
    here=Path(globals().get('__file__','.')).resolve().parent
    options=[here.parent/'J46'/name,here.parent/'publishJ46'/name,Path.cwd().parent/'publishJ46'/name,here/name]
    if '--j46' in sys.argv:options=[Path(sys.argv[sys.argv.index('--j46')+1])]
    file=next(p for p in options if p.is_file())
    assert hashlib.sha256(file.read_bytes()).hexdigest()=='69a0a107f4567a77edddd7a58fdc5229e2459b65032bdee14f33399a97335f83'
    D=runpy.run_path(str(file))
    assert all(D[q]==globals()[q] for q in ('Brow','Bcol','Crow','Ccol','Arow','Acol'))
    for key in ('B','C'):assert bcmap(key)==D['bcmap'](key)
    print('J46 and J45 replayed. Same raw maps. No global decision.')
