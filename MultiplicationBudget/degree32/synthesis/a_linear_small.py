"""Dominant linear quartic: close the small-K complement to the finite line."""
from functools import lru_cache
from a_linear_head import G1,ctx,zero,one,l,g,S,R

# G1 uses K as amplitude. Replace unbounded G by its inverse in the slot g.
pole=[ctx.from_dict({mm[:4]+(degree-mm[4],)+mm[5:]:c for mm,c in pp.to_dict().items()})
      for pp,degree in zip(G1,[0,1,1,1,2,2,2,2])]


def check():
    # Rewriting with G^{-1}=0, U=W=0. This gives exact divisibility.
    off={1:0,2:0,4:0}
    assert not pole[1].subs(off) and not pole[2].subs(off)
    assert not (2*pole[4]+pole[3]).subs(off)
    assert not pole[5].subs(off)
    assert not (pole[7]+(4-S[13])*pole[3]).subs(off)
    # First derivative in 1/G after the first three rows, with L still free.
    cut={0:0,1:0,2:0,4:0,6:0,34:4,**{jj:0 for jj in range(7,34)}}
    def derivative(pp):
        return (pp.derivative(4)+3*l*l*pp.derivative(1)+
                (2*l**3-one/2)*pp.derivative(2)+28*l*l*pp.derivative(34)).subs(cut)
    assert [derivative(pp) for pp in pole[1:6]]==[0,0,0,2*l*l,24*l*l]
    assert pole[3].derivative(34).subs(cut)==-1
    for i in (1,2,3,4,5,7):
        assert not pole[i].subs(cut)
    n=3
    terms=[]
    for vv in pole:
        st={}
        for mm,cc in vv.to_dict().items():
            d=mm[4]+mm[3]+2*mm[6]+17*mm[0]+sum(mm[k]*(23-k) for k in range(7,22))+sum(mm[k]*(34-k) for k in range(22,34))
            if d>n:
                continue
            assert mm[0]==0
            key=((mm[1],mm[2],sum(mm[22:])),d)
            xx=tuple(0 if k in (1,2,34) else v0 for k,v0 in enumerate(mm))
            st.setdefault(key,{})[xx]=st.setdefault(key,{}).get(xx,0)+cc
        terms.append([(k,d,ctx.from_dict(dd)) for (k,d),dd in st.items()])
    vals=[[vv]+[zero]*n for vv in (zero,zero,4*one)]

    @lru_cache(None)
    def power(m,d):
        if not any(m):
            return zero if d else one
        i=next(j for j,h in enumerate(m) if h)
        ex=tuple(v0-int(j==i) for j,v0 in enumerate(m))
        return sum((vals[i][k]*power(ex,d-k) for k in range(d+1)),zero)

    def coef(i,d):
        return sum((pp*power(ex,d-d0) for ex,d0,pp in terms[i] if d0<=d),zero)

    for d in range(1,n+1):
        ys=[coef(i,d) for i in range(1,4)]
        vals[0][d],vals[1][d],vals[2][d]=-ys[0]/2,-ys[1]/2,ys[2]
        power.cache_clear()
        assert not any(coef(i,d) for i in range(1,4))
        assert coef(0,d)==(4*R[14] if d==1 else 0)
        if d<3:
            assert not any(coef(i,d) for i in (4,5,7))
    def pure(pp):
        return pp.subs({j:0 for j in range(7,35)})
    A=ctx.gen(6)
    assert [pure(coef(j,3)) for j in (4,5,7)]==[
        g*(2*l**2-15*l*g+9*g**2/2-4*A),
        g*(24*l**2+12*l*g-5*g**2-16*A),
        g*(88*l**2-28*l*g-g**2-68*A)]
    # When the original R14 is zero in the residue field, do not drop
    # the weight-two physical S14 and R13/R15 terms.
    for i,c,d in [(4,-1,2),(5,19,-16),(7,46,-32)]:
        assert coef(i,3).subs({33:0})==pure(coef(i,3))+g*(c*S[14]+d*R[13])
    print("Polar G: exact divisibility, R14 pivot and all three heads over R14=0 checked.")


def third():
    # Change to alpha=u, eps=K/u, W,L,G all divisible by eps.
    # The physical a is zero at the limit.
    from a_uniform_axis import E, W, L, G, r, zz
    rows=[]
    for pp,j in zip(E,[1,1,1,1,2,2,2,2]):
        out=zz
        for mm,c in pp.to_dict().items():
            h=mm[0]+mm[2]+mm[3]+mm[4]+3*mm[35]-j
            assert h>=0
            if h or mm[6] or mm[35] or sum(mm[7:34]):
                continue
            out+=c*W**mm[2]*L**mm[3]*G**mm[4]*r**mm[34]
        rows.append(out)
    assert rows[1]==2*G and rows[2]==3-r
    assert rows[6]==2*L*G*r+r**3/4-3*r**2/2+2*r+2
    assert 4*rows[6].subs({4:0,34:3})==5
    print("R15 dominant u-axis: the sixth projection gives 5/4.")


if __name__=="__main__":
    check()
    third()
