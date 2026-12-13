"""J15: 3 real charts x 40 signed axes, in raw gate coordinates. No numeric solver."""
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

def run(seeds):
    global F,J,guards
    data={}
    for line in seeds.splitlines():
        key,j,*row=line.split()
        assert key in ('A','B','C') and len(row)==27
        assert (key,int(j)) not in data
        data[key,int(j)]=[int(z) for z in row]
    need=tags+[-i for i in tags if i%2==0]
    assert len(need)==40 and set(data)=={(k,i) for k in 'ABC' for i in need}
    delta={'A':Q(5,10**10),'B':Q(4,10**7),'C':Q(2,10**7)}
    for key in 'ABC':
        F,guards=amap() if key=='A' else bcmap(key)
        J=[[g.derivative(i) for i in range(27)] for g in F]
        symmetry(key)
        print('chart',key,'monomials',sum(len(g) for g in F),'radius',delta[key],flush=True)
        vals=[]
        for axis in need:
            value,eps,mar,v,D=check(key,axis,data[key,axis],delta[key])
            if '--cross' in sys.argv:cross(key,v,D)
            vals.append((value,eps,mar,axis))
        bound=max(vals)
        print('40 signed axes passed; worst rH*1000 <',1+int(1000*bound[0]),'at signed axis',bound[3])
        if '--cross' in sys.argv:
            print('40 upstream outputs and 1080 derivative columns passed in',key)
    print('3 x 40 raw inverse boxes; odd-axis reflection covers all 3 x 54 signed directions')
run(Path(__file__).with_name('axis-seeds.txt').read_text(encoding='ascii'))
