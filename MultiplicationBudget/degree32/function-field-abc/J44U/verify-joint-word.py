"""MF-25 J44U. Exact comparison, not a numerical search for covering discs."""
import sys
from collections import Counter
from flint import fmpq as Q, fmpq_poly as P, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
cross='--cross' in sys.argv
if cross:
    import a_orientation as ao, tail_signs as old
X=P([0,1])
E=(0,1,2,4)
low=(3,*range(5,20))
high=tuple(range(20,33))

def sqroot(Y,m):
    assert Y.degree()==2*m and Y[2*m]==1
    F=X**m
    for i in range(m-1,-1,-1):
        F+=X**i*((Y[m+i]-(F*F)[m+i])/2)
    assert (Y-F*F).degree()<m
    return F

def raw(which,args,Y):
    assert len(args)==27
    if not cross:return
    if which=='A':
        a=[ao.QQ(int(t.p),int(t.q)) for t in args]+[ao.QQ(0)]*4
        out=[Q(t.numerator,t.denominator) for t in ao.ordered(a)[0]]
    else:
        a=args+[Q(0)]*4
        out=old.b_output(a) if which=='B' else old.output(a,-1)
    assert len(out)==33 and all(out[i]==Y[i] for i in low+high)

def charts(H,Z,V):
    S=sqroot(H,16)
    x,y,z=S[14],S[13],S[11]
    A,B,q,*w,be,ga=Z
    assert len(w)==8
    v0,v1,v2=V
    a,b,o,j,n4,n2,m3,m2=w
    e=X**4+a*X**2+b*X
    d,f=x-a,y-b
    g=z-a*f-b*d
    chi=g-A*f-B*d+2*A*B
    D=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9
    F=sqroot(H+(q*T+j*X**8)**2,16)
    M=F-(F%X**4)+m3*X**3+m2*X**2
    h=M[12]-o-a*d
    t6=M[10]-o*(A+a)-b*f-h*d
    t5=M[9]-o*(B+b)-a*g-h*f
    t3=M[7]-o*(chi+a*B+b*A)-a*t5-b*t6-h*g
    T+=g*X**7+t6*X**6+t5*X**5+t3*X**3
    U=M-(T+o*D)*e-h*T
    assert U.degree()<=8 and U[7]==0 and U[1]==U[0]==0
    N=q*T+j*D+n4*X**4+n2*X**2
    GA=M*M-N*N+be*T+ga*D
    LA=(2*M,2*X*M,-2*X*N)
    Y=(M+v0+v1*X)**2-(N+v2*X)**2+be*T+ga*D
    assert all(Y[i]==(GA+sum(k*col for col,k in zip(LA,V)))[i] for i in low)
    raw('A',[A,B,chi,d,f,t6,t5,t3,a,b,o,h]+[U[i] for i in (8,6,5,4,3,2)]+[v1,v0,q,j,n4,n2,v2,be,ga],Y)
    c4,c2,c1,c0,n4,n2,n1,n0=w
    chi=5*A*B/2-A*y-B*x+2*z/3
    D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    n=n4*X**4+n2*X**2+n1*X
    N=q*D+n+n0
    M=sqroot(H//D+N**2,12)
    d,f=M[10],M[9]
    assert d==x-A/2 and f==y-B/2 and M[7]==chi+A*f+B*d-2*A*B
    G=D*(M*M-N*N)+be*M+ga*D
    LB=tuple((M+N)*X**i for i in (4,2,1))
    LC=tuple(D*X**i for i in (4,2,1))
    src=[A,B,c4,chi,c2,c1,c0,d,f]+[M[i] for i in (8,6,5,4,3,2,1,0)]+[q,n4,n2,n1]
    raw('B',src+[n0,*V,be,ga-q*be],G+sum(k*col for col,k in zip(LB,V)))
    raw('C',src+[-2*q*n0,v0-2*n0*n4,v1-2*n0*n2,v2-2*n0*n1,ga-n0*n0,be],
        G+sum(k*col for col,k in zip(LC,V)))
    for Z0 in (GA,G):
        assert all(Z0[i]==H[i] for i in high)
    for c in LA+LB+LC: assert c.degree()<20
    return [Mat([[F[i]] for i in low]) for F in (GA,G,G)],[
        Mat([[col[i] for col in L] for i in low]) for L in (LA,LB,LC)]

def norm(W):
    return (W.transpose()*W)[0,0]
def sm(W):
    B,*rest=W
    for r in rest:B+=r
    return B

def audit(G,L,Z,V,p,u,lam,eps):
    K0=1+sum(v*v for v in Z)+sum(norm(G[i]-G[j]) for i in range(3) for j in range(i))
    C=sm([l.transpose()*l for l in L])
    assert C.det()>0
    def det10(w):
        t=sum(z*z for z in w)
        R=t*p-sm([wi*wi*g for wi,g in zip(w,G)])
        M=sm([wi*l for wi,l in zip(w,L)])
        B=M.transpose()*M+lam*t*C
        a=M.transpose()*R
        c=norm(R)+t*t*(lam*K0-eps**2)
        D=Mat([[B[i,j] for j in range(3)]+[a[i,0]] for i in range(3)]
              +[[a[i,0] for i in range(3)]+[c]])
        v=B.solve(a)
        val=norm(R-M*v)+lam*(t*t*K0+t*(v.transpose()*C*v)[0,0])-eps**2*t*t
        assert B.det()>0 and D.det()==B.det()*val
        return D.det(),v,M.rank()
    assert sum(t*t for t in u)==1
    a,v,r=det10(u)
    b,w,r2=det10([-3*x for x in u])
    assert b==a*3**10 and w==(-3)*v and r==r2
    F=sm([ui**2*g+ui*(l*V) for ui,g,l in zip(u,G,L)])
    K=K0+(V.transpose()*C*V)[0,0]
    assert K>=1
    b2=[x*x*K/(1+x*x*K) for x in u]
    i=max(range(3),key=lambda j:b2[j])
    t=max(b2[j]/b2[i] for j in range(3) if j!=i)
    R=F-G[i]-u[i]*(L[i]*V)
    T=K*sum(u[j]**2+u[j]**4 for j in range(3) if j!=i)
    assert norm(R)<=T and T*(1-t)<=4*t
    return r

def red(word):
    stack=[]
    for ch in word:
        if stack and stack[-1]==ch:stack.pop()
        else:stack.append(ch)
    return ''.join(stack)
def edge_counts(word):
    v=0
    cnt=Counter()
    for letter in word:
        i='ABC'.index(letter)
        u=v^(1<<i)
        cnt[min(u,v),max(u,v)]+=1 if u>v else -1
        v=u
    assert v==0
    return cnt
def comm(x,y):return x+y+x[::-1]+y[::-1]
def wordcheck():
    a,b,c='BCBC','CACA','ABAB'
    for i,m in enumerate((a,b,c)):
        edges=edge_counts(m)
        assert len(edges)==4 and all(not(v&(1<<i)) for edge in edges for v in edge)
    word=red(comm(comm(a,b),c))
    assert word and not any(edge_counts(word).values())
    for x,y,z in [('',b,c),(a,'',c),(a,b,'')]:
        assert not red(comm(comm(x,y),z))
    print('Joint commutator reduced =',word,'length',len(word),'edge totals all zero')

ranks=Counter()
for n in range(14):
    r=lambda i:Q(((-1)**(i+n))*(i*i+i*n+n-4),13+n)
    H=X**32+sum(r(i)*X**i for i in range(20,31))
    Z=[r(i+4) for i in range(13)]
    if n<3:Z[2]=Q(0)
    if n==1:Z[6]=Z[7]=Z[8]=Q(0)
    if n==2:Z=[Q(0)]*13; H=X**32
    V=[r(i) for i in range(5,8)]
    G,L=charts(H,Z,V)
    p=Mat([[r(i+3)] for i in low])
    lam=Q(2,n+2);eps=Q(n+1,6)
    x,y=r(4),r(9)
    m=1+x*x+y*y
    us=[[Q(i==j) for j in range(3)] for i in range(3)]
    us+=[[(2-m)/m,2*x/m,2*y/m],[Q(-1,3),Q(2,3),Q(2,3)]]
    for u in us:
        ranks[audit(G,L,Z,Mat([[v] for v in V]),p,u,lam,eps)]+=1
print('14 exact triples incl. q=0; homogeneous Schur tests by mixed rank:',sorted(ranks.items()))
assert min(ranks)<3
wordcheck()
if cross:print('All 42 upstream comparisons on the full ordered slots passed.')
