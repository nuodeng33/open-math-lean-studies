"""First odd direction at a normalized tenth slot. Characteristic zero throughout."""
from itertools import permutations
from reflection_sixth import (a,b,d,f,g,x,t,u,c,w,ctx,odd,even,W,L,V,P,S,
    r11,r10,r9p,r7p,r6,r5,r3,J0,h,K,B,l,q9,q7,O,Z)


def head(pol):
    return pol.subs({0:1,10:0,11:0,12:0,13:0,14:0})


def ev(pol):
    return head(even(pol))


def lin(pol):
    return head(odd(pol))


def pencil():
    H = 40*b-15*w
    assert lin(h)==H and lin(B-2*l)*5==-H
    assert lin(J0-P[11])==(-3*d-3*x/2+O*5/2)*H+5*w/2
    assert lin(S[7])==(-3*d**2-3*d*x+5*d-x**2/2+5*x/2+O*3/10)*H+2*f*g/3+(5*d+5*x/2-O/2)*w
    # The term -3*x*H/2 in J0-P11 is -3*P11/2 even when x is unbounded.
    assert lin(J0+P[11]/2)==(-3*d+O*5/2)*H+5*w/2
    tail = r3-W[2]*r5-W[1]*r6
    for row,lead,mixed in [(r6,K,-2*f),(r5,B-2*l,-2*g),(tail,h,-2*J0+P[11])]:
        assert row.derivative(6).derivative(6).derivative(6)==6*lead
        assert row.derivative(6).derivative(8)==mixed
        assert not row.derivative(8).derivative(8)
    for row,idx,slot in [(r6,6,f),(r5,5,g),(r3,3,L[3])]:
        project=ev if idx==6 else lin
        assert not project(row.derivative(8)+S[idx]-(u-2*t)*slot).subs({5:0})
    print('Tenth slot: positive conic, cubic terms, and all constant-column slopes checked.')


def substitute(poly,idx,num,den):
    """Clear a known nonzero denominator before specializing one variable."""
    degree = int(poly.degrees()[idx])
    if degree<=0:
        return poly
    out=Z
    for mon,co in poly.to_dict().items():
        ex=list(mon)
        k=int(ex[idx])
        ex[idx]=0
        out += ctx.from_dict({tuple(ex):co})*num**k*den**(degree-k)
    return out


def strip(poly,unit):
    assert poly and unit
    while not poly%unit:
        poly=poly//unit
    return poly


def det3(rows):
    out=Z
    for p in permutations(range(3)):
        n=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        out+=(-1)**n*rows[0][p[0]]*rows[1][p[1]]*rows[2][p[2]]
    return out


def minor(rows,indices):
    return det3([[rows[i].derivative(j) for j in (1,4,9)] for i in indices])


def f_zero():
    E6, L10, L6 = [ev(p0).subs({3:0}) for p0 in (S[6],r10,r6)]
    J=L10.derivative(6)
    assert J==L6.derivative(8)==2*(60*d**3-150*d**2-18*d+5)/3
    assert J.gcd(L10.subs({6:0})).is_constant()
    assert E6.subs({5:0})==-J
    t_num=-L10.subs({6:0})
    # L6=c*J+polynomial of t-degree 3.
    c_num=-substitute(L6.subs({8:0}),6,t_num,J)
    assert L6.subs({8:0}).degrees()[6]==3
    def spec(p0):
        pp=lin(p0).subs({3:0})
        return substitute(substitute(pp,8,c_num,J**4),6,t_num,J)
    rr=list(map(spec,(S[7],r11,r9p,r7p)))
    checks=[]
    for idx in [(0,1,2),(0,1,3)]:
        m0=strip(minor(rr,idx),J)
        checks.append(E6.resultant(m0,5))
    common=checks[0].gcd(checks[1])
    assert [int(p0.degrees()[2]) for p0 in checks]==[99,81]
    assert common.degrees()[2]==3 and strip(common,J).is_constant()
    print('F=0: two eliminants in d, degrees', [int(p0.degrees()[2]) for p0 in checks],
          'common divisor supported on J=0, J already excluded.')


def x_zero(escaped):
    # f nonzero. Set u to the unique solution of S6=0.
    E6=ev(S[6]).subs({5:0})
    assert E6.derivative(7)==f
    num=-E6.subs({7:0})
    def spec(pp):
        z=substitute(lin(pp).subs({5:0}),7,num,f)
        return substitute(z,6,num,2*f) if escaped else z
    rr=list(map(spec,(S[7],S[5],S[3],f*r11+h*r10,q9)))
    assert all(p0.derivative(8)==0 for p0 in rr)
    L10=ev(r10).subs({5:0})
    assert L10.derivative(8)==0
    top=strip(minor(rr,(0,1,2)),f)
    assert top.degrees()[3]==7
    common=Z
    degrees=[]
    for ii in ((0,1,3),(0,1,4),(0,2,4)):
        det=minor(rr,ii)
        necessary=strip(det if escaped else L10.resultant(det,6),f)
        eq=top.resultant(necessary,3)
        degrees.append(int(eq.degrees()[2]))
        common=common.gcd(eq)
    assert degrees == ([77,68,84] if escaped else [122,136,152])
    assert common and common.is_constant()
    print('x=0, c pole' if escaped else 'x=0, c integral', degrees, 'gcd 1')


def model():
    """Whole remaining four-variable system. Nonzero f and x only."""
    E6,L10,L6=map(ev,(S[6],r10,r6))
    assert E6.derivative(7)==f and L10.derivative(8)==x*f
    num,cn=-E6.subs({7:0}),-L10.subs({8:0})

    def clean(p0):
        return strip(strip(p0,x),f)

    def spec(pp):
        z=substitute(lin(pp),7,num,f)
        return clean(substitute(z,8,cn,x*f))

    rr=list(map(spec,(S[7],S[5],S[3],f*r11+h*r10,q9,q7,r5,r3)))
    low=clean(substitute(L6,8,cn,x*f))
    minors={(i,j):clean(minor(rr,(0,i,j))) for i in range(1,8) for j in range(i+1,8)}
    assert rr[0].derivative(4)==2*f/3
    for eq in [low,*minors.values()]:
        assert all(deg==0 for i,deg in enumerate(eq.degrees()) if i not in (2,3,5,6))
    top=minors[1,2]
    assert tuple(top.degrees()[i] for i in (2,3,5,6))==(8,7,8,0)
    assert top.to_dict()[(0,0,0,7,0,0,0,0,0,0,0,0,0,0,0)]==10*O/27
    assert all(sum(exp)==7 for exp in top.to_dict() if exp[3]==7)
    assert low.degrees()[6]==3 and minors[1,4].degrees()[6]==1
    print('Remaining nonzero chart: one even equation and 21 minors in d,f,x,t.')
    return low,minors


if __name__=='__main__':
    pencil()
    f_zero()
    x_zero(True)
    x_zero(False)
    model()
