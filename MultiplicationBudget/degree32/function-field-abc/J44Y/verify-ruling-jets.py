"""MF-25 J44Y. Formal inverse jets and compatibility of a potential on the SAME four targets."""
import sys
from itertools import combinations_with_replacement as comb
from flint import fmpq_mat as Mat, nmod_mat, nmod_mpoly_ctx as NJ
from flint import fmpq as Q, fmpq_mpoly_ctx as CT
if not __debug__: raise RuntimeError('enable assertions')
tags=[3,*range(5,31)]
E=(0,1,2,4)
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
def c(F,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in F.to_dict().items() if e[-1]==i})
def cross(key,g):
    assert c(g,32)==1 and not c(g,31)
    if '--cross' not in sys.argv:return
    v=[Q(i*i+2*i-3,37) for i in range(1,28)]
    if key=='A':
        a=[ao.QQ(int(t.p),int(t.q)) for t in v]+[ao.QQ(0)]*4
        y=[Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
    else:
        a=v+[Q(0)]*4
        y=old.b_output(a) if key=='B' else old.output(a,-1)
    assert len(y)==33 and all(c(g,i)(*v,Q(0))==y[i] for i in tags+[31,32])


t0=[8,6,5,3]
ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
vs=ctx.gens()
def vals(r):return r(*withs)
withs=[Q(i*i+2*i-3,37) for i in range(1,28)]+[Q(0)]
def J(xs):return Mat([[vals(r.derivative(i)) for i in range(27)] for r in xs])

def values(key,lst,kk):
    X=vs[-1] if kk is None else cj.gen(4)
    def cut(u):return u if kk is None else cj.from_dict({a:int(v) for a,v in u.to_dict().items() if sum(a[:-1])<=kk})
    if key=='A':
        A,B,chi,d,f,t6,t5,t3,al,be,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,s=lst
        D=X**8+A*X**6+B*X**5+chi*X**3
        T=X**12+d*X**10+f*X**9+cut(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        M=cut((T+cut(o*D))*(X**4+al*X**2+be*X)+gam*T)+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
        N=cut(q*T+j*D)+n4*X**4+n2*X**2+n1*X
        return cut(M**2-N**2+r*T+s*D),[D]
    v=lst
    A,B,c4,chi,c2,c1,c0,d,f=v[:9]
    D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+cut(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(k*X**i for k,i in zip(v[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=v[17:21]
    U=cut(q*D)+u4*X**4+u2*X**2+u1*X
    V=v[22]*X**4+v[23]*X**2+v[24]*X+v[25]
    if kk is None:bridge_data[:]=[D,M,U]
    if key=='B':
        W=U+v[21]
        return cut(D*cut(M*M-W*W)+V*(M+W)+v[26]*D),[D]
    return cut(D*cut(M*M-U*U+v[21]*D+V)+v[26]*M),[D,M-cut(D*(X**4+(d-A)*X**2+(f-B)*X))]
def alpha(n,d=4):
    return [tuple(L.count(i) for i in range(d)) for L in comb(range(d),n)]

def rational_check(key,Y,dirs):
    cross(key,Y)
    JY=J([c(Y,i) for i in tags])
    Ji=JY.inv()
    T=Mat([[Ji[i,tags.index(j)] for j in t0] for i in range(27)])
    L=Mat([[vals(c(F,i)) for F in dirs] for i in t0])
    assert L.rank()==len(dirs)
    for F in dirs:
        assert not any(c(F,i) for i in tags if i not in t0)
        assert not any((J([c(F,i) for i in t0])*T*L).entries())
    if key=='A':return JY
    D,M,N=bridge_data
    A,B,_,chi=vs[:4];q=vs[17]
    k,l=vs[7]-A,vs[8]-B
    h=chi-A*l-B*k+2*k*l
    th=[2*q*k*l,-q*l,-q*k,q]
    dth=J(th)*T
    omega=Mat([[1,vals(A),vals(B),vals(chi)]])*dth
    assert omega==(vals(h)*J([q])+Q(3,5)*vals(q)*J([h]))*T
    assert J([chi-A*B])*T+vals(l)*J([A])*T+vals(k)*J([B])*T==Mat(1,4)
    # Compute [X^-1] M dD / D by monic division of M.
    R=M;U=0*D
    for j in range(4,-1,-1):
        r=c(R,8+j)*vs[-1]**j;U+=r;R-=r*D
    assert not c(R,7)
    # [X^-1] R dD / D as coefficient of X^7 in (R dD mod D).
    s=Mat(1,4)
    for j in range(7):
        Z=R*vs[-1]**j
        for i in range(12,7,-1):Z-=c(Z,i)*vs[-1]**(i-8)*D
        s+=vals(c(Z,7))*J([c(D,j)])*T
    assert s==2*vals(q)*omega
    theta=Mat([[0]+[vals(c(R,i)) for i in t0[1:]]])
    assert dth.rank()==(2 if key=='C' else 3)
    if key=='C':
        nonzero=theta*dth
        assert all(nonzero.entries())
        print('C Theta=',theta.entries()[1:],'(0,Theta) dtheta mod 65521=',
              [int(r.p)*pow(int(r.q),-1,65521)%65521 for r in nonzero.entries()])
    print(key,'res(M d log D)=2 q omega exact in four directions; dtheta rank',dth.rank())
    return JY

def run(key,Y,JY,pr):
    global cj
    cj=NJ.get(['a','b','c','d','X'],pr)
    def mp(r):return (int(r.p)*pow(int(r.q),-1,pr))%pr
    Kmax=3 if key=='C' else 4
    Ji=nmod_mat([[mp(r) for r in row] for row in JY.tolist()],pr).inv()
    # Invert the full chart coefficient by coefficient, with all 23 other targets frozen.
    ss=[cj.constant(mp(w)) for w in withs[:-1]]
    for k in range(1,Kmax+1):
        Y0,L=values(key,ss,k)
        ys=Y0.to_dict()
        es=alpha(k)
        T=nmod_mat([[(int(k==1 and i in t0 and a[t0.index(i)]==1)-int(ys.get(a+(i,),0)))%pr for a in es] for i in tags],pr)
        R=Ji*T
        for i in range(27):
            ss[i]+=cj.from_dict({a+(0,):int(R[i,j]) for j,a in enumerate(es)})
    Y0,L=values(key,ss,Kmax)
    ys=Y0.to_dict()
    for i in tags:
        assert int(ys.get((0,0,0,0,i),0))==mp(vals(c(Y,i)))
        for k in range(1,Kmax+1):
            for a in alpha(k):
                assert int(ys.get(a+(i,),0))==int(k==1 and i in t0 and a[t0.index(i)]==1)
    ls=[p.to_dict() for p in L]
    for k in (Kmax,):
        var=[a for d in range(2,k+3) for a in alpha(d)]
        vs={a:i for i,a in enumerate(var)}
        rows=[]
        for p in ls:
            ds=[(a[:-1],t0.index(a[-1]),int(w)) for a,w in p.items() if a[-1] in t0]
            for d in range(k+1):
                for a in alpha(d):
                    for i in range(4):
                        row=[0]*len(var)
                        for b,j,t in ds:
                            n=[x-y for x,y in zip(a,b)]
                            if min(n)<0:continue
                            n[i]+=1;z=n[i];n[j]+=1
                            row[vs[tuple(n)]]+=(t*z*n[j])
                        rows.append(row)
        # A coefficient row is [z^a] of one component of (Hess f) L, with f in ordinary powers.
        A=nmod_mat(rows,pr)
        B=nmod_mat([r[10:] for r in rows],pr)
        rank=A.rank();deg0=10-rank+B.rank()
        assert (len(var),rank,deg0)==((121,115,0) if key=='C' else (205,174,0))
        print(key,'p',pr,'order',k,'PDE matrix',len(rows),'x',len(var),'rank',rank,'projected Hessian dim',deg0)

bridge_data=[]
for key in 'ABC':
    Y,dirs=values(key,vs[:-1],None)
    JY=rational_check(key,Y,dirs)
    for p in (65521,1000003):run(key,Y,JY,p)
print('PASS: no generic affine-in-four-target potential constant in slope along these readouts; no coverage claim.')
