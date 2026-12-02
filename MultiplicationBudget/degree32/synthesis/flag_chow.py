"""Integral projective-bundle pushforwards and one ordered-flag inverse witness."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from bc_common import add, coef, divide, mul, scale, src


def inverse_witness():
    H = src.add(src.mono(8),src.mono(6,2),src.mono(5,-1),src.mono(3,3))
    M = src.add(src.mono(4),src.mono(2,-2),src.mono(1))
    T = src.add(src.mono(12),src.mono(7,7),src.mono(6,2),src.mono(5,-1),src.mono(3,2))
    h = Q(3-2*1-(-1)*(-2)+2*(-2)*1)
    E = [src.mono(1),src.mono(2),src.mono(4)]
    e = src.linear([-1,2,1],E)
    w = src.linear([2,3,-1],E)
    b = 2
    P = mul(add(H,e),add(T,scale(b,H),w))
    t = add(scale(3,H),src.linear([-1,2,-4],E))
    s = add(scale(-2,T),scale(-3,H),src.linear([3,-2,4],E))
    D = add(T,t)
    f = mul(add(P,s),D)
    # Allow arbitrary earlier readout perturbations in each subspace.
    pp = add(P,scale(5,T),scale(-2,H),src.mono(4,3))
    ff = add(f,scale(7,P),scale(-2,T),src.mono(2,4))
    head = divide(add(pp,scale(-1,mul(H,T))),H)[0]
    col = add(scale(b,H),mul(M,e))
    assert [coef(head,i) for i in (8,6,5,3)]==[coef(col,i) for i in (8,6,5,3)]
    prefix = divide(T,add(H,e))[1]
    Pi, low = divide(P,T)
    recovered = add(mul(Pi,t),scale(-2,T),divide(mul(low,t),T)[0])
    check = add(divide(add(ff,scale(-1,mul(P,T))),T)[0],scale(-1,recovered))
    check = add(check,scale(-coef(check,8),H))
    assert all(not x or i in (0,1,2,4) for i,x in enumerate(check))
    middle = add(mul(Pi,M),scale(-1,T))
    middle = add(middle,scale(-coef(middle,8),H))
    end = divide(P,D)[1]
    end = add(end,scale(-coef(end,8),H))
    assert h and any(coef(prefix,i) for i in (3,5,6,7))
    assert any(coef(middle,i) for i in (5,6))
    assert any(x for i,x in enumerate(end) if i not in (0,1,2,4))
    print("Flag guards:", h, (coef(prefix,6),coef(prefix,5)),
          (coef(middle,6),coef(middle,5)), (coef(end,11),coef(end,10)))


def inverse_chern(nvars, degree, roots):
    """Coefficient table of product (1-linear form)^(-multiplicity)."""
    terms = {(0,)*nvars:1}
    for powers,multiplicity in roots:
        for _ in range(multiplicity):
            for j in range(degree):
                for m,c in list(terms.items()):
                    if sum(m)!=j:
                        continue
                    for i,v in enumerate(powers):
                        if not v:
                            continue
                        k=list(m)
                        k[i]+=1
                        k=tuple(k)
                        terms[k]=terms.get(k,0)+v*c
    return {m:c for m,c in terms.items() if sum(m)==degree}


def bundle_integrals():
    raw=inverse_chern(2,17,[((1,0),1),((0,1),4),((1,1),4),((2,1),1),((1,2),1)])
    assert 2*raw[6,11]+raw[7,10]==257330486480
    flag=inverse_chern(4,17,[((1,0,0,0),1),((0,1,0,0),1),((0,0,0,1),3),
                             ((1,0,0,1),1),((0,0,1,1),3),
                             ((1,0,1,1),1),((0,1,1,1),1)])
    top=defaultdict(int)
    for (a,t,c,d),v in flag.items():
        if c<4 or d<5:
            continue
        for i in range(d-4):
            e=t+i
            k=a+c-4+d-5-i
            if e==5:
                top[k,0]+=v
            if e==6:
                top[k+1,0]-=v
                top[k,1]+=v
            if e==7:
                top[k+1,1]-=v
    assert dict(top)=={(3,0):71934075184,(2,1):54075270351}
    assert top[3,0]+2*top[2,1]==180084615886
    fixed=inverse_chern(3,14,[((1,0,0),1),((0,0,1),4),((0,1,1),4),((1,1,1),1)])
    number=sum(v for (t,c,d),v in fixed.items() if c==4 and d>=5 and t+d-5==5)
    assert number==429788340
    both=inverse_chern(4,18,[((1,0,0,0),1),((0,1,0,0),1),((0,0,1,0),3),
                             ((0,0,1,1),4),((1,0,1,1),1)])
    terms=defaultdict(int)
    for (a,y,d,b),coef in both.items():
        if min(d,b)<5:
            continue
        for i in range(d-4):
            for j in range(b-4):
                power=y+i+j
                aleft=a+d-5-i+b-5-j
                if power==5:
                    terms[aleft,0]+=coef
                if power==6:
                    terms[aleft+1,0]-=coef
                    terms[aleft,1]+=coef
                if power==7:
                    terms[aleft+1,1]-=coef
    assert dict(terms)=={(3,0):81055467743,(2,1):64532834163}
    assert terms[3,0]+2*terms[2,1]==210121136069
    last=inverse_chern(3,15,[((1,0,0),1),((0,1,0),3),((0,1,1),5)])
    assert sum(coef for (y,d,b),coef in last.items() if min(d,b)>=5)==688556880
    print("Virtual Segre integrals: 257330486480, 180084615886, 429788340,"
          " 210121136069, 688556880.")


def primitive_block():
    # Each product of two ideals of smooth curves has zero mixed
    # E1^2 E2, E1 E2^2 here. The final addend 4 is only in char 2.
    char0=64-12*(1+2)+(2+6)
    ref2=64-12*(4+1)+(8*2+2)
    # The missing pyramid has primitive edges (2,0,-2),(0,1,-1)
    # in the plane x+y+z=3 and its apex is one lattice step below.
    edges=[[2,0,-2],[0,1,-1],[0,0,1]]
    twice_triangle=sum((-1)**sum(i>j for n,i in enumerate(s) for j in s[n+1:])*
                       edges[0][s[0]]*edges[1][s[1]]*edges[2][s[2]] for s in permutations(range(3)))
    node=2*abs(twice_triangle)
    assert (char0,ref2,node)==(36,22,4)
    for pluck,curve,expected in [(char0,18,(4,14,4)),(ref2+node,14,(2,10,4))]:
        schubert=(pluck-2*curve+4,curve-4,4)
        assert schubert==expected
    print("Three-dimensional block: Schubert tests (4,14,4) and (2,10,4).")


if __name__=="__main__":
    inverse_witness()
    bundle_integrals()
    primitive_block()
