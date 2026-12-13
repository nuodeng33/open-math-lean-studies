"""The only varying summand of the A index on the four low labels."""
import a_index_zero as s
from flint import fmpq_mpoly_ctx
from a_index_zero import P,Q,z,idx,sg,buildpt,sample,total


def check():
    slots=(22,24,25,27)
    for h in [s.N,s.M,s.F,s.G,s.E,s.Y]:
        assert all(s.names[j] not in h.free_symbols for j in slots)
    for h in [*s.gg.eqs,s.pp,s.qq,s.dd,s.bb,s.Mer,s.Aer,s.Ber]:
        assert all(not h.derivative(j) for j in slots)
    # Compute the first 11 square-root coefficients, allowing variation
    # of R8, R6, R5. The other coefficients in the radicand are free.
    ctx=fmpq_mpoly_ctx.get(("w","b8","b6","b5")+tuple("t"+str(i) for i in range(2,12)))
    w,r8,r6,r5,*labels=ctx.gens()
    hh=[ctx.constant(1),-w/2]
    for i,h in enumerate(labels,2):
        v=h-w*{8:r8,10:r6,11:r5}.get(i,0)
        hh.append((v-sum(hh[j]*hh[i-j] for j in range(1,i)))/2)
    f,g,h=hh[-3:]
    assert f.derivative(1)==-w**2/4 and not f.derivative(2) and not f.derivative(3)
    assert g.derivative(2)==-w/2 and not g.derivative(3)
    assert h.derivative(2)==-w**2/4 and h.derivative(3)==-w/2
    print("Only Z9 depends on R8,R6,R5. All five nonzero slopes checked.")

    pt=buildpt(dict(enumerate(sample,7)))
    hh=[P([1])]
    for i in range(1,10):
        hh.append(((pt[23-i] if i>1 else 0)-z*pt[35-i]/pt[34]
                   -sum((hh[j]*hh[i-j] for j in range(1,i)),P([])))/2)
    f=hh[9]
    assert f.degree()==9 and idx(f,1)==1 and f.gcd(f.derivative()).degree()==0
    assert f(Q(-3,10))==Q(945515188041,2621440000000) and f[0]==Q(-83,32)
    assert pt[34]<0
    i,t=total(pt)
    assert i-t[-1]==1
    for r5,r6,want in [(0,0,0),(0,1000,2),(-1000,-1000,0)]:
        pt[24],pt[25]=Q(r5),Q(r6)
        i,t=total(pt)
        assert i==want and i-t[-1]==1
        print("R5, R6, I =",r5,r6,i)


if __name__=="__main__":
    check()
