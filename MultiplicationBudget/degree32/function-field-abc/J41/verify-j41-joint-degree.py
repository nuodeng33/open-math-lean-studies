"""J41. Weighted ABC source checks, Y29=1, Y3 tails and local prism/trace checks.
This script does NOT enumerate the MF-25 branch divisors.
"""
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

def sig(z):
    return int(z>0)-int(z<0)

def grid(x,p=10**27):
    return Q(x.p*p//x.q,p)
def lip(f,v,r,k,w):
    # absolute-coefficient majorant differentiated at |v|+r*w.
    a=[abs(x)+r*y for x,y in zip(v,w)]
    b=Q(0)
    for m,c in f.to_dict().items():
        z,d,d2=abs(c),0,0
        for x,y,ex in zip(a,w,m):
            for _ in range(ex):
                z,d,d2=z*x,x*d+y*z,x*d2+2*y*d
        b+=d if k==1 else d2
    return b
def check(key,axis,seed,delta):
    target=[sig(axis)*int(i==abs(axis)) for i in tags]
    def lin(v):
        D=Mat([[d(*v) for d in row] for row in J])
        f=Mat([[g(*v)-t] for g,t in zip(F,target)])
        return D,f
    v=[Q(t,10**11) for t in seed]
    D,f=lin(v)
    step=D.solve(f)
    v=[grid(t-step[j,0]) for j,t in enumerate(v)]
    D,f=lin(v)
    B=D.inv()
    rows=B.tolist()
    b=B*f
    w=[max(Q(1,1000),sum(map(abs,u))) for u in rows]
    w=[Q((z*10**6).p//(z*10**6).q+1,10**6) for z in w]
    r=2*delta
    h0=[lip(g,v,r,2,w) for g in F]
    H=max(sum(abs(e)*b0 for e,b0 in zip(row,h0))/w0 for row,w0 in zip(rows,w))
    err=max(abs(b[i,0])/w[i] for i in range(27))
    margin=min(abs(g(*v))/lip(g,v,r,1,w) for g in guards)
    assert err<delta/100 and r*H<Q(49,100)
    assert margin>r
    assert all(sum(map(abs,u))<=wi for u,wi in zip(rows,w))
    return r*H,err,margin,v,D

def symmetry(key):
    if key=='A':
        odd=(1,2,4,6,7,9,14,16,18,24)
        flip=(20,21,22,23,24)
    else:
        odd=(1,3,5,8,11,13,15,20,24)
        flip=(17,18,19,20) if key=='C' else ()
    for i,g in zip(tags,F):
        for m in g.monoms():
            assert (sum(m[j] for j in odd)-i)%2==0
            assert sum(m[j] for j in flip)%2==0

def cross(key,v,D):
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


seeds="""A 3 -57572866320 -26705092859 58847480967 -66327933149 -61013334969 44996645477 -54023100950 -5862894224 66327933149 61013334969 28514977865 15478969294 -32859557838 -16423402480 -42173717818 8021109527 87056789053 46285200528 -75615549719 22663856890 84237325164 -1100083259 101529142876 -7156117271 8224337572 -67867539511 213759418307
B 3 40939644493 123220955975 -26464825530 126115553294 28879203784 -57198681478 105825314283 -20469822247 -61610477988 19517617107 32227925366 23503404666 22162080560 -59908654967 -15428471557 28365792754 18502092398 -8708126509 25984793951 13833698989 13667657909 48726856286 -120127213185 30199658502 -36372637275 -69352505991 58657216306
C 3 -86849433716 26417457551 -133739247377 -57358530712 113977652980 34239995456 34711611778 43424716858 -13208728775 95155214201 53213628154 -24937044739 92384307437 21335699016 20859604619 -25666192923 66993031273 49922995823 100874302773 -101507373660 -5514551216 -16769080041 -195272474647 31502414626 -29591485559 -333009992385 -111378070126"""
def source_weights(k):
    if k=='A':return [2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24]
    common=[2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11]
    return common+([12,16,18,19,20,24] if k=='B' else [16,20,22,23,24,20])
assert tags==[3,*range(5,31)]
for line in seeds.splitlines():
    k,j,*row=line.split()
    assert len(row)==27 and j=='3'
    F,guards=amap() if k=='A' else bcmap(k)
    w=source_weights(k)
    assert len(w)==27 and min(w)>0
    for i,p in zip(tags,F):
        assert {sum(a*b for a,b in zip(w,e)) for e in p.monoms()}=={32-i}
        assert all(max(e)<=6 for e in p.monoms())
    for p in guards: assert len({sum(a*b for a,b in zip(w,e)) for e in p.monoms()})==1
    gs=F[0].context().gens()
    Y29=2*(gs[4]+gs[9]) if k=='A' else gs[1]+2*gs[8]
    assert Y29==F[tags.index(29)]
    symmetry(k)
    J=[[g.derivative(i) for i in range(27)] for g in F]
    value,eps,mar,v,D=check(k,3,[int(z) for z in row],Q(5,10**10))
    if '--cross' in sys.argv:cross(k,v,D)
    print(k,'monomials',sum(len(g) for g in F),'weights, reflection, Y29 and Y3 box OK;',
          '1000*rH <',1+int(1000*value),'det sign',sig(D.det()))
if '--cross' in sys.argv: print('All three original outputs and 81 exact derivative columns OK.')
for d in (1,26):
    a=1
    for k in range(d):
        aa=(-1)**(d-k)*a
        assert a+(-1)**(d-k-1)*aa==0
        a=aa
    print('Prism orientation recurrence degree',d,'maximum support',d+1)
# Model trace checks. For s^e = c*t at t = +/-1, compute the power basis
# trace matrix by taking traces of powers of the multiplication matrix.
for e in range(1,13):
    for c in (-1,1):
        for t in (-1,1):
            Z=Mat([[int(i==j+1)+c*t*int(i==0 and j==e-1)
                    for j in range(e)] for i in range(e)])
            W=Mat([[int(i==j) for j in range(e)] for i in range(e)])
            tr=[]
            for j in range(2*e-1):
                tr.append(sum(W[i,i] for i in range(e)))
                W=W*Z
            gram=Mat([[tr[i+j] for j in range(e)] for i in range(e)])
            vec=[[int(i==0) for i in range(e)]]
            diag=[e]
            for j in range(1,(e+1)//2):
                for s in (-1,1):
                    vec.append([int(i==j)+s*int(i==e-j) for i in range(e)])
                    diag.append(2*s*e*c*t)
            if e%2==0:
                vec.append([int(2*i==e) for i in range(e)])
                diag.append(e*c*t)
            V=Mat(vec)
            assert V.det()!=0
            assert V*gram*V.transpose()==Mat([[int(i==j)*diag[i] for j in range(e)] for i in range(e)])
            assert sum(sig(x) for x in diag)==1+(e%2==0)*c*t
print('Local monomial trace sanity check: e=1..12, both signs on both sides.')
# For arbitrary simultaneous real crossings (small sanity check, not a bound):
for odd in range(5):
    for plus in range(5):
        for minus in range(5):
            N=odd+plus+minus;S=plus-minus
            assert (N+S,N-S)==(odd+2*plus,odd+2*minus)
            assert (N==abs(S) and N>0)==(odd==0 and ((plus>0) != (minus>0)))
print('Mixed one-sided test OK; no global coverage conclusion.')
