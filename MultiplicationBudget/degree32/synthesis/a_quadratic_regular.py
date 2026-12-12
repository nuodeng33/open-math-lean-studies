"""All regular points, including L=0, on the last A line. Slot eps is x=L-1."""
from a_quadratic_quartic import normal,solve,phys
from a_quadratic_line import ke
from a_uniform_axis import V,v,eps as x,U,G,J,q,delta,zz,o,sub

S=v[20]
Z=v[5]
A=(-v[14]+v[16]*v[21]/2+v[17]*S/2-3*v[19]*S*v[21]/8+v[19]*J/2
   -S**3/8+S*v[21]**3/32-3*v[21]**2*J/8)


def thin():
    inc=(1+2*x)*(U+1+2*x)+4*G-Z
    src=[sub(pp,{3:o+x}) for pp in ke[:7]]
    init={1:-o-2*x,2:zz,34:zz,4:zz}
    c2=x*(2*x+1)*v[21]/2
    c4=-(x-o/2)*(v[19]-v[21]**2/4)-(x+o/2)*v[33]*q
    wt={**phys,38:3,5:6,35:6}
    vals,out,_=solve([*src[:3],inc-c2-c4,*src[3:]],wt,9,init,pole=3)
    assert vals[2][3]==-x*q
    assert not any(any(hh[:9]) for hh in out[4:])
    a,b,c,d=[hh[9] for hh in out[4:]]
    P=c+2*d
    assert P.derivative(5)==2*x**4*S
    cs=[2*x*S*a-q*P,2*S*b-((x-1)*q+S)*P,S*c-(2*q-S)*P]
    # Reduction by delta*q, zero in the associated graded comparison.
    def reduce(z):
        return V.from_dict({mm:c0 for mm,c0 in z.to_dict().items() if not mm[35]*mm[38]})
    assert [reduce(z) for z in cs]==[2*x**3*S*A-x*S**2*delta/2,
        (2*x**2-2*x+1)*S**2*delta/4,(8*x**2+2*x-1)*S**2*delta/2]
    print("Corrected fourth coordinate. Nine orders and both coprime obstructions verified.")


def wide():
    src=[]
    for i,pp in enumerate(ke[:7]):
        dic={}
        for mm,c0 in pp.to_dict().items():
            k=sum(mm[j]*val for j,val in phys.items())
            h=mm[38]+mm[2]+mm[34]-int(i!=1)
            assert k+3*h>=0
            if mm[35] or k+h>10:continue
            key=(*mm[:38],k+h,*mm[39:])
            dic[key]=dic.get(key,0)+c0
        src.append(sub(V.from_dict(dic),{3:o+x}))
    initial={1:-o-2*x,2:(2*x-o)/4,34:-x,4:zz}
    _,res,_=solve(src,{38:1},10,initial)
    assert not any(any(yy[:8]) or yy[9] for yy in res[4:])
    aa=res[5][8]
    assert not res[5][8]+2*res[6][8] and not normal(4*res[4][8]-(x-1)*aa)
    assert len(aa)==115 and aa.subs({j:0 for j in phys})==715*v[3]**6*q**8/8192
    wt=lambda m:sum(m[j]*val for j,val in phys.items())
    assert all(m[0]-m[3]==wt(m)-6 and wt(m)<=9 for m in aa.monoms())
    assert not any(aa.derivative(j) for j in range(7,14))
    assert V.from_dict({m:c for m,c in aa.to_dict().items() if wt(m)==9})==-4*x**3*q**8*A
    bb=res[5][10]+2*res[6][10]
    cc=normal(4*res[4][10]-(x-1)*res[5][10])
    assert bb.derivative(13)==-5*x**2*(2*x+1)*q**10/2
    assert bb.derivative(12)==2*x**2*(2*x+1)*q**10
    assert cc.derivative(13)==-x**2*(x+3)*(2*x-1)*q**10/2
    assert cc.derivative(12)==-2*x**2*(x-1)*(2*x+1)*q**10
    print("Orders 8 and 10, single-variable direction and all S6,S5 pivots verified.")


if __name__=='__main__':
    thin()
    wide()
