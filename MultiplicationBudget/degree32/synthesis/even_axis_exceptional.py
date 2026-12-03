"""The exceptional constant coefficient in the marked-sextic angular chart."""
from flint import nmod_poly
from even_axis_first import first


def specialized(data,a0,b0):
    R,f,g,_,_=data
    a,b,c,v,t=R.gens()
    subs={0:a0,1:b0}
    linear=f.derivative(4)
    slope=linear.derivative(3).subs(subs).to_dict()[(0,)*5]
    angular_v=-linear.subs({0:a0,1:b0,3:0})/slope
    value=f.subs({**subs,4:0}).compose(a,b,c,angular_v,t)
    last=g.subs(subs).compose(a,b,c,angular_v,t)
    return value,value.resultant(last,2)


def fibre(f,p,j):
    data={k[j]:int(v.numerator)*pow(int(v.denominator),-1,p)%p for k,v in f.to_dict().items()}
    return nmod_poly([data.get(i,0) for i in range(max(data)+1)],p)


def types(fs,p):
    curves=[fibre(f,p,j) for f,j in zip(fs,(2,4))]
    if [f.degree() for f in curves]!=[3,15] or any(f.gcd(f.derivative()).degree() for f in curves):
        return None
    return [sorted(a.degree() for a,e in f.factor()[1]) for f in curves]


def main():
    from even_axis_divisor import inverse
    data=first()
    R,f,g,_,_=data
    a,b,c,v,t=R.gens()
    ft=f.derivative(4);f0=f.subs({4:0})
    assert ft.derivative(3)==-4*a-R.constant(1)/2
    locus=ft.resultant(f0,3)
    assert locus.degrees()==(8,5,3,0,0)
    fs=specialized(data,2,3)
    assert types(fs,109)==[[3],[15]]
    assert types(fs,73)==[[1,1,1],[1,1,1,1,2,3,3,3]]
    expected=[((0,1),[1,2],[1,2,4,8]),((0,2),[1,1,1],[1,2,2,2,3,5]),
              ((0,3),[3],[3,3,9]),((1,0),[1,2],[1,1,2,3,8])]
    for pt,cs,ts in expected:
        assert types(specialized(data,*pt),29)==[cs,ts]
    pt={0:2,1:1,2:3,3:0}
    assert fibre(g.subs(pt),7,4).gcd(fibre(g.subs(pt),7,4).derivative()).degree()==0
    den=lambda r:int(r.numerator)*pow(int(r.denominator),-1,7)%7
    scalar=lambda pol:den(pol.to_dict().get((0,)*5,0))
    assert scalar(ft.subs(pt))==scalar(f0.subs(pt))==0
    assert scalar(locus.derivative(2).subs(pt))!=0
    det,ct,res,values=inverse([2,0,3,1,2,3,1],7)
    assert (det,ct,res,values[-3:])==(6,4,[0,0,1,1,2],(4,5,1))
    print("Exceptional chart: degree-three gate and degree-five lift. Arithmetic and geometric monodromy are the full wreath product of S5 by S3.")

if __name__=="__main__":
    main()
