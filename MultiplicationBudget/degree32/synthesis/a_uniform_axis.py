"""Two-scale bound for the two small-shift axes of the A norm."""
from flint import fmpq_mpoly_ctx
from a_shift_high import ctx, ee, twin
from a_joint_certificate import amplitude

# Slots indexed 22..33 now hold the original ratios R_j/R_15.
V=fmpq_mpoly_ctx.get(tuple(ctx.names())+('delta','T','p','q','rho','J'))
v=V.gens()
eps,U,W,L,G,B,A=v[:7]
r,delta,t,p,q,rho,J=v[34:]
o=V.constant(1)
zz=V.constant(0)


def graded(poly,deg):
    out={}
    for mm,cc in poly.to_dict().items():
        j=amplitude(mm)-deg
        assert j>=0 and mm[0]>=3*j
        m=(mm[0]-3*j,*mm[1:],j,0,0,0,0,0)
        assert m not in out
        out[m]=cc
    return V.from_dict(out)


E=[graded(pp,dd) for pp,dd in zip(ee+[twin],[2,3,3,3,5,5,5,5])]


def sub(pp,changes):
    args=list(v)
    for jj,val in changes.items():
        args[jj]=val
    return pp.compose(*args)


def oriented(i):
    return sub(E[i],{21:p+4*A,20:q+4*B,18:t+3*A*q+3*B*p+12*B*A})


def lowest(pp,wt):
    def weight(mm):
        return sum(mm[j]*k for j,k in wt.items())
    h=min(map(weight,pp.monoms()))
    return h,V.from_dict({mm:c for mm,c in pp.to_dict().items() if weight(mm)==h})


def scaleaxis(i,axis=2):
    return sub(oriented(i),{axis:o,**{jj:r*v[jj] for jj in range(22,34)}})


def check():
    dwt={0:3,1:1,3:1,4:2,35:2,36:-1}
    pwt={0:1,1:1,37:1,34:1,36:1}
    lead={}
    for ii,dh,ph in [(0,1,1),(1,3,1),(2,2,0),(3,2,1),(5,4,1),(7,3,1)]:
        pp=scaleaxis(ii)
        h,part=lowest(pp,dwt)
        assert h==dh and lowest(pp,pwt)[0]==ph
        assert all(sum(mm[j]*k for j,k in pwt.items())==ph for mm in part.monoms())
        lead[ii]=part
    assert lead[0]==2*U-t*(L**2+delta/4)+L*r
    assert lead[1]==eps+2*U*(G-L**2-delta/2)+p*L*(L**2+3*delta/4)
    assert lead[2]==2*G-2*L**2-delta
    # The linearized system at fixed target coefficients must be invertible
    # over every residue field, including r a unit.
    axis={0:0,1:0,3:0,4:0,35:0}
    for ii,jj,slope in [(2,4,2),(1,0,1),(0,1,2)]:
        assert scaleaxis(ii).derivative(jj).subs(axis)==slope
    for ii,jj in [(2,1),(1,1),(1,4),(0,4)]:
        assert not scaleaxis(ii).derivative(jj).subs(axis)
    for l0,d0,want in [(o,zz,[-3*r+4*t-3*p,8*p,-4*t-2*p]),
                       (zz,o,[-r/2-3*p/4,p/4,-t])]:
        args={0:-p*l0*(l0**2+3*d0/4),3:l0,35:d0,
              1:(t*(l0**2+d0/4)-r*l0)/2,4:l0**2+d0/2}
        assert [sub(lead[ii],args) for ii in (3,5,7)]==want
    print("All two-weight bounds and both triangular residual systems verified.")


if __name__=='__main__':
    check()
