"""Purely ramification-theoretic exclusion of the second, small weight-16 cell."""
from flint import nmod_mpoly_ctx
from even_axis_binary_lift import true_rows


def main():
    weight=(-7,-6,-4,-3,-9,-2,-7,-11,-6,-12)
    R,fs=true_rows(weight)
    v,c,b,a,t,e,l,g,s,k=X=R.gens()
    F=nmod_mpoly_ctx.get(R.names(),2)
    red=lambda p:F.from_dict({m:int(q)%2 for m,q in p.to_dict().items()})
    vv,cc,bb,aa,tt,ee,ll,gg,ss,kk=F.gens()
    q=list(map(red,fs));P=cc+aa**2;J=vv+cc+bb*aa
    assert q[0]==J*P**2 and q[1]==bb*ss**2+bb*kk+ss**3
    assert q[2]==J*(cc*ee+gg)+bb**3*ee
    assert q[5]==(cc*ee+gg)*P**2 and q[6]==(vv*ee+bb*aa*ee+gg)*P**2
    assert q[7]==ss*(ee+ss) and q[8]==(ss**2+kk)*(aa*ee+ee+ll)
    x=list(F.gens());x[1]=aa*aa;x[0]=vv+aa*aa+bb*aa;x[5]=ss;x[6]=ss*(aa+1);x[7]=ss*aa*aa+gg
    assert q[2].compose(*x)==vv*gg+bb**3*ss
    assert q[3].compose(*x)==vv**2*ss+(bb**2+aa**3+tt)*gg
    assert q[4].compose(*x)==bb**2*(vv*ss+gg)
    # Substitute the three-parameter residue parametrization into the
    # actual integer equations, then divide by 2. The only denominator
    # is the monomial r^2 in the reconstructed quartic constant.
    r=v
    def at(f):
        n=int(f.degrees()[9]);x=list(X)
        x[2]=r*r;x[1]=a*a;x[0]=r**3+a*a+r*r*a;x[4]=r**3+r**4+a**3
        x[5]=s;x[6]=s*(a+1);x[7]=s*(a*a+r**3)
        terms=f.to_dict()
        return sum((R.from_dict({m[:9]+(0,):z for m,z in terms.items() if m[9]==j}).compose(*x)*
                    (s**2*r**2+s**3)**j*r**(2*(n-j)) for j in range(n+1)),R.constant(0))
    expected=[vv**3*(vv**4*(aa+1)+aa**4),
              ss*(vv+aa)*(vv**4+vv**3+vv**2*aa+vv*aa**2+aa**3)*vv**3,
              ss*(vv+1)*vv**8]
    for j,want in zip((0,5,6),expected):
        f=at(fs[j])
        assert all(int(v)%2==0 for v in f.to_dict().values())
        assert red(f//2)==want
        assert fs[j].degrees()[9]==0
    # At r=1 the three conditions have no joint root, even geometrically.
    assert (aa**4+aa+1).gcd(aa*(aa+1)*(aa*aa+aa+1)).is_constant()
    print("The indicated weight-16 position has no characteristic-zero torus lift with odd ramification, for any residue degree.")


def second_position():
    R,fs=true_rows((-7,-6,-4,-3,-9,2,-3,-7,-2,-6))
    v,c,b,a,t,e,l,g,s,k=X=R.gens();F=nmod_mpoly_ctx.get(R.names(),2)
    red=lambda p:F.from_dict({m:int(n)%2 for m,n in p.to_dict().items()})
    V,C,B,A,T,E,L,G,S,K=F.gens()
    p=list(map(red,fs));alpha=1+E;P=C+A*A;J=V+C+B*A
    assert p[0]==J*P**2 and p[1]==B*(A*A+K)
    assert p[7]==B*(L+(A+1)*alpha)
    assert p[2]==J*(C*alpha+G)+B**3*alpha
    assert p[5]==(C*alpha+G)*P**2 and p[6]==((V+B*A)*alpha+G)*P**2
    x=list(F.gens());x[1]=A*A;x[0]=V+A*A+B*A;x[6]=alpha*(A+1);x[7]=alpha*A*A+G
    assert p[2].compose(*x)==V*G+B**3*alpha
    assert p[3].compose(*x)==V**2*alpha+(B*B+A**3+T)*G
    assert p[4].compose(*x)==B*B*(V*alpha+G)
    r=v;alpha=1+e
    x=list(X);x[2]=r*r;x[1]=a*a;x[0]=r**3+a*a+r*r*a;x[4]=r**3+r**4+a**3
    x[6]=(a+1)*alpha;x[7]=alpha*(a*a+r**3);x[9]=a*a
    assert red(fs[8].compose(*x))==(E+1)*V**3*(V+A+S+1)
    x[8]=r+a+1
    expected=[V**3*(V**4*(A+1)+A**4),
              (E+1)*(V+A)*(V**4+V**3+V*V*A+V*A*A+A**3)*V**3,
              (E+1)*(V+1)*V**8]
    for i,w in zip((0,5,6),expected):
        h=fs[i].compose(*x)
        assert all(int(c)%2==0 for c in h.to_dict().values())
        assert red(h//2)==w
    assert (A**4+A+1).gcd(A*(A+1)*(A*A+A+1)).is_constant()
    print("The other weight-16 position is also impossible in odd ramification.")

if __name__=="__main__":
    main()
    second_position()
