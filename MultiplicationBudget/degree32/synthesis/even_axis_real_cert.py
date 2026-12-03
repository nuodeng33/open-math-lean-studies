"""Exact real simple angles of the marked sextic; rational contraction certificates."""
from pathlib import Path
import json
from flint import fmpq, fmpq_mat
from even_axis_native import build

RADIUS=fmpq(1,2**112)
SCALE=2**192
DATA=Path(__file__).with_name("even-axis-real-centres.json")


def system():
    C,F=build(None)
    x=list(C.gens())
    x[11]=F[6].subs({11:0})
    x[7]=F[7].compose(*x).subs({7:0})/2
    rows=[f.compose(*x) for i,f in enumerate(F) if i not in (6,7)]
    # The active tenth residual is the fifth even coefficient after division by D.
    v,c,b,a,t,e,l2,l1,l0,s,k,z=C.gens()
    D=[t,v,c,b,a,-C.constant(1)/2,C.constant(1)]
    g=[C.constant(0)]*16+[C.constant(1)]
    for i in reversed(range(11)):
        lead=g[6+i]
        for j in range(6):
            g[i+j]-=lead*D[j]
    guards=[e,a+s/2-C.constant(3)/8,-g[5]]
    ix=[i for i in range(12) if i not in (7,11)]
    def terms(f):
        return [(tuple(int(k[i]) for i in ix),z) for k,z in f.to_dict().items()]
    return list(map(terms,rows)),[[terms(r.derivative(j)) for j in ix] for r in rows],list(map(terms,guards))


def evaluate(pol,x):
    return sum((c*prod(row[i] for i,row in zip(k,x) if i) for k,c in pol),fmpq(0))


def prod(items):
    out=fmpq(1)
    for x in items:
        out*=x
    return out


def powers(point):
    return [[fmpq(1),x,x**2,x**3,x**4,x**5,x**6,x**7] for x in point]


def bound(pol,m,order):
    if order==1:
        return sum(abs(c)*d*m**(d-1) for k,c in pol if (d:=sum(k))>=1)
    return sum(abs(c)*d*(d-1)*m**(d-2) for k,c in pol if (d:=sum(k))>=2)


def newton(rows,jac,point):
    pp=powers(point)
    fx=fmpq_mat([[evaluate(f,pp)] for f in rows])
    J=fmpq_mat([[evaluate(f,pp) for f in r] for r in jac])
    B=J.inv()
    step=B*fx
    return B,[step[i,0] for i in range(10)]


def verify(rows,jac,guards,point):
    B,step=newton(rows,jac,point)
    m=max(fmpq(1),max(abs(x) for x in point)+RADIUS)
    op=max(sum(abs(B[i,j]) for j in range(10)) for i in range(10))
    H=max(bound(f,m,2) for f in rows)
    L=op*H*RADIUS
    assert L<1 and max(map(abs,step))+L*RADIUS<RADIUS
    pp=powers(point)
    for g in guards:
        assert abs(evaluate(g,pp))>RADIUS*bound(g,m,1)
    return int(evaluate(guards[-1],pp)>0)


def main():
    rows,jac,gs=system()
    certified=[]
    signs=[]
    for row in json.loads(DATA.read_text(encoding="ascii")):
        assert len(row)==10
        point=[fmpq(n,SCALE) for n in row]
        signs.append(verify(rows,jac,gs,point))
        assert all(max(abs(x-y) for x,y in zip(point,other))>2*RADIUS for other in certified)
        certified.append(point)
    assert len(certified)==29 and sum(signs)==10
    print(f"Certified {len(certified)} real boxes with unit E, w and tenth residual; {sum(signs)} of the latter are positive.")


if __name__=="__main__":
    main()
