"""Exact verification of the 149 solutions of the six joint heads, saturated at b^2.
All ambient coefficients are integral, with integer outward rounding for root signs.
The data are untrusted. No external solver is invoked.
"""
from ast import literal_eval
from pathlib import Path
import lzma
from hashlib import sha256
from flint import fmpz_poly as PZ
from math import lcm
from joint_six_replay import check_rows,evaluate,upper_bound
from a_joint_certificate import integer_rows

def data():
    buf=Path(__file__).with_name("a_joint_149.xz").read_bytes()
    assert sha256(buf).hexdigest()=="30e94d56ca208fb779b1f04f3e02705184b3928675e07f171f9cb1a6614e5643"
    return literal_eval(lzma.decompress(buf).decode("ascii"))


def read(s):
    assert s[:5]==[0,7,149,['Z','g','K','u','w','b','l'],[0,0,0,0,0,0,1]]
    z=s[5][1]
    f=PZ(z[0][1])
    d=PZ(z[1][1])
    assert f.degree()==149 and d==f.derivative() and f.gcd(d).degree()==0
    D=lcm(*(a[1] for a in z[2]))
    assert D and all(D%a[1]==0 for a in z[2])
    den=d*D
    coords=[PZ(a[0][1])*(-D//a[1]) for a in z[2]]
    test=coords[0]*coords[-1]-den*den
    assert (test//f)*f==test
    return f,coords[1:]+[den*PZ([0,1])],den


def tally(ans):
    print("real",len(ans),"positive Y",sum(t[0]>0 for t in ans))
    for tau in (1,-1):
        pairs=[(-tau*f6*r*s,f6*j*r*y*s) for y,s,t,r,f6,j in ans]
        counts=[(sum(e==q for e,i in pairs),sum(i for e,i in pairs if e==q)) for q in (1,-1)]
        assert counts==([(18,4),(13,5)] if tau==1 else [(13,5),(18,4)])
        print("tau sign",tau,"(real count, signed count) at each end",counts)
    return ans



def jacobian():
    # theta=t, tau=h. Columns (G,j,U,W,Y,L,t) -> original shifted coordinates.
    import sympy as sp
    G,j,U,W,Y,L,t,h=sp.symbols("G j U W Y L t h")
    r=-2*j+2*W+2*U-4*L
    s=U-Y-1+2*L
    v=W+1+2*L
    # Block triangular factorization via (r,s,v,L,G,Y,t).
    J1=sp.Matrix([r,s,v,L,G,Y,t]).jacobian([G,j,U,W,Y,L,t])
    Z=sp.Matrix([1/(t**3*Y),1/(t**2*Y)]).jacobian([Y,t])
    r,s,v=sp.symbols("r s v")
    J2=sp.Matrix([t**9*Y**4*h/r,t**3*Y*h*s/r,t**2*Y*h*v/r,
                  t**5*Y**2*h*(1-L)/r,t**10*Y**4*h**2*G/r**2]).jacobian([r,s,v,L,G])
    assert sp.cancel(J1.det()*J2.det()*Z.det()+2*h**6*Y**9*t**23/r**7)==0
    # All exponents of the auxiliary square root b must be even.
    from a_shift_high import ee
    from a_joint_certificate import amplitude
    w=(8,14,15,12,24,3,2,*range(16,1,-1),*range(29,16,-1))
    fields=(29,38,39,41,65,65,67)
    powers=(2,3,3,3,5,5,5)
    parity=(1,0,1,1,1,1,1)
    for f,k,D,p in zip(ee,fields,powers,parity):
        assert f.degrees()[22]==int(k==67)
        for m in f.monoms():
            assert sum(a*b for a,b in zip(w,m))==k
            assert amplitude(m)>=D
            assert (k-16*D-p)%2==0
    assert sum(fields)-17*sum(powers)==-98
    assert sum(fields)-16*sum(powers)-sum(parity)==-78
    print("Shifted coordinate Jacobian, seven weights and descent verified.")


if __name__=="__main__":
    jacobian()
    s,plan,proposals=data()
    f,C,D0=read(s)
    rows=integer_rows()
    check_rows(f,C,D0,rows,149)
    tally(evaluate(f,C,D0,proposals,rows,512))
    upper_bound(plan,rows,6,924,775)
