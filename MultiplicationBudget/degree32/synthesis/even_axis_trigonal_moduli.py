"""Basis-invariant trace functions of the actual plane quartic, and the low conic reflection."""
from itertools import combinations_with_replacement
from math import factorial
from flint import fmpq, nmod_mat
from even_axis_trigonal import rows, cleared, model


def conic_reflection():
    ring,_,f=rows()
    v,c,b,a,t,e,l,_,h,s,k,_=ring.gens()
    p=cleared(f[9]-5*f[8]/2,0,-f[1].subs({0:0}),f[1].derivative(0))
    p=cleared(p,6,-f[7].subs({6:0}),f[7].derivative(6))
    mixed=p.derivative(10).derivative(5)
    left=p.derivative(10).subs({5:0})
    right=p.derivative(5).subs({10:0})
    value=left*right-mixed*p.subs({5:0,10:0})
    x=list(ring.gens())
    x[3]=fmpq(3,4)-s-a
    x[2]=b-2*a-s+fmpq(3,4)
    assert value and value.compose(*x)==value and mixed.compose(*x)==-mixed


def invariants(F,modulus):
    # Tensor entries use the homogeneous coordinates (c,k,1).
    tensor={}
    for m,q in F.to_dict().items():
        i,j=m[1],m[10]
        n=4-i-j
        count=factorial(4)//(factorial(i)*factorial(j)*factorial(n))
        tensor[i,j,n]=int(q.numerator)*pow(count*int(q.denominator),-1,modulus)%modulus
    def coefficient(indices):
        return tensor.get(tuple(indices.count(j) for j in range(3)),0)
    pairs=list(combinations_with_replacement(range(3),2))
    C=nmod_mat([[coefficient(u+v) for v in pairs] for u in pairs],modulus)
    D=[1 if i==j else 2 for i,j in pairs]
    inv=C.inv()
    index={q:i for i,q in enumerate(pairs)}
    def H(i,j,k,l):
        u=index[tuple(sorted((i,j)))]
        v=index[tuple(sorted((k,l)))]
        return int(inv[u,v])*pow(D[u]*D[v],-1,modulus)%modulus
    sym=nmod_mat([[(H(i,j,k,l)+H(i,k,j,l)+H(i,l,j,k))*D[u]*D[v]*pow(3,-1,modulus)%modulus
                    for v,(k,l) in enumerate(pairs)] for u,(i,j) in enumerate(pairs)],modulus)
    op=C*sym
    return [sum(int(mat[i,i]) for i in range(6))%modulus for mat in (op**2,op**3,op**4)]


def main():
    conic_reflection()
    F=model(2,3,1)[0]
    p=19
    base=invariants(F,p*p)
    assert base==[120,120,59]
    derivative=[]
    for coords in ((2+p,3,1),(2,3+p,1),(2,3,1+p)):
        out=invariants(model(*coords)[0],p*p)
        assert all((x-y)%p==0 for x,y in zip(out,base))
        derivative.append([((x-y)//p)%p for x,y in zip(out,base)])
    assert derivative==[[0,12,16],[2,12,14],[6,10,4]] and int(nmod_mat(derivative,p).det())==4
    reflected=model(fmpq(-9,4),fmpq(-5,4),1)[0]
    assert invariants(F,p)==[6,6,2] and invariants(reflected,p)==[2,18,16]
    print("The low bilinear incidence admits sign exchange; its two smooth generic quartics are not geometrically isomorphic.")
    print("The three abstract-curve invariants have Jacobian determinant 4 modulo 19.")


if __name__=="__main__":
    main()
