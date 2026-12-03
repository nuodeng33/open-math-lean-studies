"""Seven exceptional x-values on the simple vertical boundary section."""
from pathlib import Path
import json
from flint import nmod_poly
from d1_horizontal_upper import universal_rows
from d1_horizontal_boundary import toric,RAYS
from d1_finite_poles import hyperbola
from d1_native_rur import F,p


def main(slope=0):
    C,raw=universal_rows(with_last=True,slope=slope)
    ring=list(C.gens());eps,u,v,t,g,A,B,k,l=ring[:9]
    a,b=A-2*k,B-2*l
    def angular(f):
        sub=ring[:];sub[4]=3*t/5
        data={}
        for e,c in f.compose(*sub).to_dict().items():
            j=e[3]-e[1]-e[2]
            one=C.from_dict({(0,)*5+e[5:]:c})
            data[j]=data.get(j,0)+one*(-5*a/8)**e[1]*(-5*b/8)**e[2]
        return {j:f for j,f in data.items() if f}
    rows=[toric(C,f,RAYS[0]) for f in raw]
    r4=angular(rows[4].subs({0:0}));r5=angular(rows[5].subs({0:0}))
    assert set(r4)==set(r5)=={0,1}
    assert r4[0]*r5[1]==r4[1]*r5[0]
    # Relative normalization of the raw rows: B*n^3 multiplies the
    # actual low remainder; B multiplies the high coefficient constraints.
    nb=raw[2].derivative(4).subs({0:1,1:0,4:0})/(B+slope*A)
    combined=a*rows[3]-b*rows[2]+6*nb*(a*rows[1]-b*rows[0])/5
    Ray=angular(combined.derivative(0).subs({0:0}))
    assert list(Ray)==[0]
    zz=Ray[0]/nb
    supp=hyperbola(zz)
    assert (min(k[1] for k in supp),max(k[1] for k in supp))==(-4,3+int(bool(slope)))
    doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    Y=doc["Y"];gamma=(7*Y[2]*Y[3]-8*Y[5])*pow(15,-1,p)%p
    constants=[Y[2],Y[3],gamma]+[Y[j] for j in range(4,18) if j!=5]
    degree=7+int(bool(slope));pp=[0]*(degree+1)
    for idx,c in supp.items():
        z=c.numerator*pow(c.denominator,-1,p)%p
        for y,j in zip(constants,idx[2:]):z=z*pow(y,int(j),p)%p
        pp[idx[1]+4]=(pp[idx[1]+4]+z)%p
    F.m=P7=nmod_poly(pp,p)
    assert P7.degree()==degree and P7.gcd(P7.derivative()).degree()==0
    x=F(nmod_poly([0,1],p));x.inv()
    af,bf=(Y[2]+x)/4,(Y[3]+gamma/x)/4
    kf,lf=(Y[2]-3*af)/2,(Y[3]-3*bf)/2
    globals0=[af,bf,kf,lf]+[Y[j] for j in range(4,18) if j!=5]
    def val(f,z):
        pw={}
        z=list(map(F,z))
        out=F(0)
        for e,c in f.to_dict().items():
            term=F(int(c.numerator)*pow(int(c.denominator),-1,p)%p)
            for i,ex in enumerate(e):
                if ex:
                    kk=(i,int(ex))
                    if kk not in pw:pw[kk]=z[i]**int(ex)
                    term*=pw[kk]
            out+=term
        return out
    empty=[0]*5+globals0
    tv=-val(r4[0],empty)/val(r4[1],empty)
    A0=af-2*kf;B0=bf-2*lf
    z=[0,-5*A0/(8*tv),-5*B0/(8*tv),tv,3*tv/5]+globals0
    assert not any(val(r,z) for r in rows)
    # Solve four angular equations to first order at fixed base x. The
    # fifth-target residual has leading order exactly epsilon, while the
    # ray trivialization used epsilon^3: hence pole order 2.
    M=[[val(rows[i].derivative(j),z) for j in range(5)] for i in (0,1,2,4)]
    for i in range(4):
        j=next(j for j in range(i,4) if M[j][1+i].v.gcd(P7).degree()==0)
        M[i],M[j]=M[j],M[i]
        iv=M[i][1+i].inv();M[i]=[t*iv for t in M[i]]
        for j in range(4):
            if j!=i:
                c=M[j][1+i];M[j]=[a-c*b for a,b in zip(M[j],M[i])]
    slope=[F(1)]+[-M[i][0] for i in range(4)]
    assert not sum((val(rows[3].derivative(i),z)*slope[i] for i in range(5)),F(0))
    sum((val(rows[5].derivative(i),z)*slope[i] for i in range(5)),F(0)).inv()
    print(f"{degree} simple ordinary ray zeros, each giving output pole order two.")


if __name__=='__main__':main()
