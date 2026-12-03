"""Over H=gamma=0 the original ten equations have no finite common point."""
from functools import reduce
from itertools import permutations
from flint import fmpq, nmod_mpoly_ctx, nmod_poly
from even_axis_trigonal import rows, cleared

P=1151


def original():
    ring,_,fs=rows()
    v,c,b,a,t,e,l,_,h,s,k,_=ring.gens()
    xs=list(ring.gens());xs[2]=a+fmpq(1,24);xs[9]=fmpq(3,4)-2*a
    f=[q.compose(*xs) for q in fs]
    head=3840*a**3-2400*a*a-72*a+5
    assert f[1]==head/192
    ds,dt=f[2].derivative(8),f[0].derivative(4)
    assert ds.degrees()[0]==dt.degrees()[0]==1
    assert dt*ds.derivative(0)-ds*dt.derivative(0)==-head/96
    # Universal resultant bound in v, before specializing any of the
    # six algebraic head choices. All other variables below are constants.
    reduced=[cleared(q,8,-f[2].subs({8:0}),ds) for q in f]
    reduced=[cleared(q,4,-reduced[0].subs({4:0}),dt) for q in reduced]
    degree=[[max(m[0] for m in reduced[i].to_dict() if m[1]==j) for j in range(4)] for i in (3,4)]
    weights=[]
    for perm in permutations(range(6)):
        block=[]
        for i,j in enumerate(perm):
            m=j-i if i<3 else j-i+3
            if not 0<=m<4:break
            block.append(degree[i>=3][m])
        if len(block)==6:weights.append(sum(block))
    assert max(weights)==18
    return f


def uni(f,j):
    out=[0]*(int(f.degrees()[j])+1)
    for m,c in f.to_dict().items():
        assert all(not k for i,k in enumerate(m) if i!=j)
        out[int(m[j])]=int(c)
    return nmod_poly(out,P)


def all_heads(raw):
    ctx=nmod_mpoly_ctx.get(raw[0].context().names(),P)
    fs=[ctx.from_dict({m:int(x.numerator)*pow(int(x.denominator),-1,P)%P for m,x in f.to_dict().items()}) for f in raw]
    def roots(q,n):
        factors=q.factor()[1]
        assert q.degree()==n and len(factors)==n and all(f.degree()==1 and m==1 for f,m in factors)
        return [-int(f[0])%P for f,_ in factors]
    answers=[]
    for a in roots(uni(fs[1],3),3):
        f=[q.subs({3:a}) for q in fs]
        d=f[7].derivative(5);n=-f[7].subs({5:0})
        assert d and d.is_constant() and n.is_constant()
        e=int(n.leading_coefficient())*pow(int(d.leading_coefficient()),-1,P)%P
        f=[q.subs({5:e}) for q in f]
        for k in roots(uni(f[8].resultant(f[9],6),10),2):
            g=[h.subs({10:k}) for h in f]
            d=g[8].derivative(6);n=-g[8].subs({6:0})
            assert d and d.is_constant() and n.is_constant()
            l=int(n.leading_coefficient())*pow(int(d.leading_coefficient()),-1,P)%P
            g=[h.subs({6:l}) for h in g]
            assert all(not g[i] for i in (1,7,8,9))
            answers.append(((a,e,k,l),g))
    return answers


def terminal(g):
    gates=[]
    for i,j in ((2,8),(0,4)):
        d=g[i].derivative(j);n=-g[i].subs({j:0})
        assert d and d.gcd(n).is_constant()
        gates.append((d,n))
        if j==4:
            assert all(h.degrees()[4]==1 for h in g[3:7])
        g=[cleared(q,j,n,d) for q in g]
    dh,nh=gates[0];dt,nt=gates[1]
    assert dh.degrees()[0]==1 and dt.degrees()[0:2]==(1,0) and not dt%dh
    assert nt.degrees()[1]==3
    top=nt.derivative(1).derivative(1).derivative(1)
    assert top.gcd(dh).is_constant()
    products=[g[3].resultant(g[i],1) for i in (4,5,6)]
    assert products[0].degrees()[0]==18
    common=reduce(lambda x,y:x.gcd(y),products)
    assert common.degrees()[0]==3 and not common%(dh**3)


def verify():
    results=all_heads(original())
    assert len(results)==6
    for head,system in results:
        terminal(system)
    print("Six characteristic-zero head candidates; the full ten equations have no finite solution at H=gamma=0.")


if __name__=="__main__":
    verify()
