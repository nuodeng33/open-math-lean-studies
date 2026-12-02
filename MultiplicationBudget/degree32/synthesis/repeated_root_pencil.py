"""Replay the double-outlier B cube and the repeated-root curve formulas."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from degree32.product20_cube import DEN, verify_cube
from root_pencil_curve import add, coefficient, div_monic, scale, wires
from verify_contact import deriv, gcd_mod, mul, power
from cofactor_monodromy import interpolate, mod, resultant


def jet(p, j, a):
    return sum(comb(i, j)*p[i]*a**(i-j) for i in range(j,len(p)))


def curve(bank, template, m):
    """Equivalence over any characteristic-zero algebra; only m is inverted."""
    target_degree = 32-m
    assert len(template)==target_degree+1 and template[-1]==1
    quotient, remainder=div_monic(bank[-1],template)
    pivot=[len(b)-1 for b in bank[:-1]]
    assert pivot==sorted(set(pivot)) and pivot[-1]<target_degree
    weights=[0]*7
    for j in reversed(range(7)):
        weights[j]=-coefficient(remainder,pivot[j])
        remainder=add(remainder,scale(bank[j],weights[j]))
    t=-Q(1,m)*quotient[m-1]
    expected=power([-t,1],m)
    residual=[coefficient(remainder,i) for i in range(target_degree) if i not in pivot]
    residual += [coefficient(quotient,i)-expected[i] for i in range(m-1)]
    assert len(residual)==24 and quotient[m]==expected[m]
    return t,weights,residual


def main():
    d=json.loads((HERE/'double_outlier_cube.json').read_text(encoding='utf-8'))
    verify_cube(d,target=[0]*30+[DEN,2*DEN,DEN],fixed_columns=(1,20),
                source_radius=DEN>>29,target_radius=DEN>>47)
    assert Q(7,2)*comb(32,3)-16==17344
    for cls in 'ABC':
        g=Q(1,4); shape=[Q((7*j+3)%11-5,2) for j in range(24)]
        for m in (2,3,4):
            b=wires(cls,g,shape)
            w=[0,0,0,0,-7,11,-13]
            p=b[-1]
            for reg,v in zip(b[:-1],w):
                p=add(p,scale(reg,v))
            a=Q(-3,2)
            if m==4:
                w[3]=-jet(p,3,a)/(4*a+g)
                p=add(p,scale(b[3],w[3]))
            for k in reversed(range(min(3,m))):
                w[k]=-jet(p,k,a)
                p=add(p,scale(b[k],w[k]))
            h,rem=div_monic(p,power([-a,1],m))
            assert not rem and len(h)==33-m
            t,weights,eq=curve(b,h,m)
            assert t==a and w==weights and not any(eq)
            _,_,eq=curve(b,add(h,[0]*23+[1]),m)
            assert any(eq)
            # d/dt [X^i]((X-t)^m H) = -m [X^i](P/(X-t)).
            partial=scale(mul(power([-a,1],m-1),h),-m)
            assert all(coefficient(partial,i)==
                       -m*sum(coefficient(p,j)*a**(j-i-1) for j in range(i+1,33))
                       for i in range(32))
        print(cls,"double, triple, quadruple pencils: 24 residuals and seven exact readouts")
        b=wires(cls,g,shape)
        def critical_mark(poly):
            d3=deriv(deriv(deriv(poly)))
            return add(d3,scale(mul([g/4,1],deriv(d3)),-1))
        p=1009
        u=mod(critical_mark(add(add(b[-1],scale(b[4],5)),scale(b[5],2))),p)
        v=mod(critical_mark(b[-2]),p)
        ww=mod(add(mul(deriv(u),v),scale(mul(u,deriv(v)),-1)),p)
        assert len(u)==30 and len(ww)==len(u)+len(v)-2
        for f,other in [(u,v),(v,deriv(v)),(ww,deriv(ww))]:
            assert gcd_mod(f,mod(other,p),p)==[1]
        degree=len(ww)-1
        def value(i):
            return resultant(ww,mod(add(u,scale(v,i)),p),p)
        xi=interpolate([value(i) for i in range(degree+1)],p)
        assert len(xi)==degree+1 and gcd_mod(xi,mod(deriv(xi),p),p)==[1]
        for i in (p-1,degree+4):
            assert sum(c*pow(i,j,p) for j,c in enumerate(xi))%p==value(i)
        expected={'A':(41,980,605),'B':(45,209,722),'C':(49,990,236)}
        assert (degree,xi[0],xi[-1])==expected[cls]
        print(cls,"fivefold mark S29: critical polynomial",expected[cls])
    print("quartic vertical-divisor test: degree-29 leading coefficient 17344")


if __name__=='__main__':
    main()
