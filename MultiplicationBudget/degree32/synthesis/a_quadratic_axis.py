"""Quadratic physical chart. Exact weights on the oversized u axis."""
from a_uniform_axis import E, V, v, eps, W, L, G, q, delta, r, J, o, zz, lowest, sub

S=v[20]
rows=[sub(pp,{1:o,6:o,5:(S-q)/4,18:J+3*S*v[21]/4,
              **{j:r*v[j] for j in range(22,34)}}) for pp in E[:7]]
a3={0:3,2:1,3:1,4:2,35:2,40:-1}
a2={0:2,2:1,3:1,4:2,35:2}
a1={0:1,2:1,3:1,4:1,35:1}
odd={2,34,38,40,*range(8,21,2)}
cut={j:0 for j in (*range(7,20),*range(21,34),40)}


def residues(wt,want):
    out=[]
    for i,pp in enumerate(rows):
        d,head=lowest(pp,wt)
        assert d==want[i]
        if wt!=a3:
            head=head.subs(cut)
            head=V.from_dict({mm:c for mm,c in head.to_dict().items()
                              if sum(mm[j] for j in odd)<=1})
        out.append(head)
    return out


def check():
    assert rows[0].derivative(2)==2 and rows[1].derivative(4)==2
    for i,pp in enumerate(rows):
        if i!=1:
            assert not pp.subs({j:0 for j in odd})
            assert not pp.subs({0:0,2:0,34:0,38:0,40:0})
    h3=residues(a3,[1,2,3,2,4,4,3])
    for l,d,expected in [
        (o,zz,[-eps*S/4-eps*r-3*eps*q/4+2*eps*J+q,-eps*J-3*r-3*q+4*J,
                -eps*S-2*eps*r-3*eps*q-4*q,-4*eps*J-2*q-4*J]),
        (zz,o,[-eps*S/4-eps*r-3*eps*q/4,-eps*J-r/2-3*q/4,
               -2*eps*J-q/4,-J])]:
        vals=[sub(pp,{3:l,35:d,4:l**2+d/2,2:(J*(l**2+d/4)-r*l)/2})
              for pp in h3]
        assert vals[:2]==[zz,zz]
        assert [vals[i] for i in (2,3,5,6)]==expected
    h2=residues(a2,[1,2,2,2,3,3,3])
    assert h2[:6]==[2*W+L*r,eps-2*L**2+2*G-delta,
        -eps*(S/4+r+3*q/4),eps*(r+3*q)+4*W*L-3*L**2*q-G*r-3*delta*q/4,
        eps*(-2*W+3*L*r/2+3*L*q),eps*L*(-S-2*r-3*q)]
    # For eps > D^3 with L of full size, no pure D^d term survives.
    for i,d in ((2,2),(4,3),(5,3)):
        assert lowest(rows[i].subs({0:0}),a2)[0]>=d+1
    # On eps < L < sqrt(eps), identify the same leading forms at
    # order eps*L by intersecting the two weight bounds.
    h1=residues(a1,[1,1,1,1,2,2,2])
    assert h1[:2]==[2*W+L*r+3*delta*q/4,eps+2*G-delta]
    for i in (0,4,5):
        assert lowest(h1[i],a2)[1]==h2[i]
    vals=[sub(pp,{0:o,4:(delta-1)/2,2:-L*r/2-3*delta*q/8}) for pp in h1]
    assert vals[2]==-S/4-r-3*q/4
    assert vals[3]==3*r/2+3*q-delta*(r/2+3*q/4)
    assert vals[4].subs({35:0})==L*(5*r/2+3*q)-15*r/8-15*q/4
    assert vals[5]==L*(-S-2*r-3*q)+5*S/2+4*r+3*q+delta*(-3*S/2-r+9*q/4)-delta**2*q/4
    print("Quadratic u axis: three weight bounds, two corners and five systems verified.")


if __name__=='__main__':
    check()
