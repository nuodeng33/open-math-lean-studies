"""Even-degree obstruction from the two square-zero directions."""
from itertools import product
from sympy import expand, symbols
from quarter_jet import forward


def certificate(c,p,l,j,N,M,a,b,u,v,i,o,A,B,C):
    return ((120*j*l+A)*((c-p)**2-3*p**2)-36*N*M
            +(30*a*c+240*a*p-54*a**2+12*b)*l*j
            +6*(a-c)*(l*i+j*u)-6*(l*o+j*v)
            +A*(-2*c*a+2*p*a-3*a**2+4*b)+3*B*(c+a)+4*u*i-6*C)


def verify():
    vals=list(symbols('x0:31'))
    vals[13]=-2*vals[15]
    vals[21]=-2*vals[23]
    Y0,Y1,Y2,Y3=forward(vals)
    assert expand(Y1[7])==expand(Y2[7])==0
    mirror=forward(vals[:13]+vals[21:29]+vals[13:21]+vals[29:])
    assert all(expand(h-h1)==0 for col,col1 in zip(mirror,(Y0,Y2,Y1,Y3))
               for h,h1 in zip(col,col1))
    c,p=vals[1],vals[4]
    l,n,j,m=vals[15],vals[16],vals[23],vals[24]
    a,b=Y0[7],Y0[6]
    u,v=Y1[6],Y1[5]
    i,o=Y2[6],Y2[5]
    A,B,C=Y3[6],Y3[5],Y3[4]
    N=n-(a-2*p)*l-u/3
    M=m-(a-2*p)*j-i/3
    assert expand(certificate(c,p,l,j,N,M,a,b,u,v,i,o,A,B,C))==0
    print("All four columns equivariant, completed-norm identity verified from the source.")


def check_forms():
    assert all((x*x-2*y*y)%5!=0 and (x*x-3*y*y)%5!=0
               for x,y in product(range(5),repeat=2) if (x,y)!=(0,0))
    print("Both binary blocks anisotropic mod 5.")


def endpoint():
    import quarter_k as K
    _,_,_,S=K.system()
    args=list(K.ctx.gens())
    args[4]=args[3]=args[6]=args[7]=K.one
    top=K.part(S[4],K.wt,2).compose(*args)
    cert=certificate(K.c,K.p,K.l,K.j,K.zero,K.zero,
                     K.a,K.b,K.u,K.v,K.i,K.o,K.A,K.B,K.C)
    assert 2*top==3*cert
    print("The weight-two endpoint has exactly the same identity with N=M=0.")


if __name__=="__main__":
    verify()
    check_forms()
    endpoint()
