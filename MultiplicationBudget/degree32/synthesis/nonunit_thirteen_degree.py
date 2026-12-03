"""Native seventh slot minus the ninth-slot multiple at a cubic singular prefix."""
from flint import fmpq_mpoly_ctx


def last_column():
    C=fmpq_mpoly_ctx.get(("s","M","w","a","b","P","Q","y28","y26","y25","y24","y23"))
    s,m,w,a,b,P,Q,y28,y26,y25,y24,y23=C.gens()
    one,zero=C.constant(1),C.constant(0)
    A=2*P+a;B=2*Q+b
    k=P-3*a/2;l=Q-3*b/2
    d10=A+k;d9=B+l
    Y=[one,zero,8*P,8*Q,y28,56*P*Q-30*a*b,y26,y25,y24,y23]+[zero]*8
    chi=(Y[5]-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3
    def series(c,n):
        r=[one];W=[one];T=[one];H=[one]
        for i in range(1,n+1):
            cv=lambda j:c[j] if j<len(c) else zero
            r.append(Y[i]-sum((cv(j)*r[i-j] for j in range(1,i+1)),zero))
            W.append((r[i]-sum((W[j]*W[i-j] for j in range(1,i)),zero))/2)
            T.append(W[i]-sum((cv(j)*T[i-j] for j in range(1,i+1)),zero))
            H.append(sum((cv(j)*cv(i-j) for j in range(i+1)),zero)
                     -sum((W[j]*H[i-j] for j in range(1,i+1)),zero))
        return W,T,H

    c=[one,zero,A,B,s,chi,zero,zero,zero]
    _,T,_=series(c,7)
    c[6]=2*(T[6]-a*m)/3
    c[7]=2*(T[7]-b*m)/3
    W,T,H=series(c,15)
    assert T[6]==a*m and T[7]==b*m
    n=T[9]+(A-k)*T[7]+(B-l)*T[6]
    assert not n.derivative(0) and not n.derivative(1)
    q=w*s
    D=[W[12-i]+(q*c[8-i] if i<=8 else zero)+(q*q*H[4-i]/2 if i<=4 else zero) for i in range(13)]
    for i,head,slope in ((6,A,a/3),(5,B,b/3),(3,chi,(l*a+k*b)/3)):
        offset=D[i]-head*D[8]
        assert offset.derivative(1)==slope and not offset.derivative(0)
    D[2]-=k*D[4];D[1]-=l*D[4]
    D[4]=D[0]=zero
    rev=D[::-1]
    sq=[sum((rev[j]*rev[i-j] for j in range(max(0,i-12),min(12,i)+1)),zero)
        for i in range(14)]
    L=[one]
    for i in range(1,14):
        L.append(Y[i]-sum((sq[j]*L[i-j] for j in range(1,i+1)),zero))
    J9=L[11]+D[10]*L[9]
    J7=L[13]+D[10]*L[11]+D[9]*L[10]+D[8]*L[9]
    E2=-W[14]-q*q*H[6]/2
    E1=-W[15]-q*q*H[7]/2
    # This form is before imposing the cubic on w. Thus a rate of
    # convergence w=omega+O(x) can never alter the leading two slots.
    f=w*s*(b*J7-(b*A+a*B)*J9)-2*B*(b*E2-a*E1)
    def slot(poly,i,j):
        return C.from_dict({(0,0)+k[2:]:v for k,v in poly.to_dict().items() if k[:2]==(i,j)})
    assert max(2*k[0]+k[1] for k in W[13].to_dict())==2
    assert 2*slot(W[13],1,0)==-n and slot(W[13],0,2)==a*b/3
    ninth=q*J9-2*E1
    assert max(2*k[0]+k[1] for k in ninth.to_dict())==6
    assert {e[:2] for e in ninth.to_dict() if 2*e[0]+e[1]>=5}=={(3,0),(2,1)}
    assert slot(ninth,3,0)==b*(8*w**3-10*w*w-5*one/2)
    assert slot(ninth,2,1)==b*(5*w*w/3+5*one/4)
    return C,n,f


def at_origin():
    C,n,f=last_column()
    s,m,w,a,b,P,Q,y28,y26,y25,y24,y23=C.gens()
    cub=16*w**3-20*w*w-5
    inv=16*w*w/5-4*w
    assert (w*inv-1)%cub==0
    assert max(2*k[0]+k[1] for k in f.to_dict())==4
    top={k[:2] for k in f.to_dict() if 2*k[0]+k[1]==4}
    assert top=={(2,0),(1,2)}
    def at(i,j):
        return C.from_dict({(0,0)+k[2:]:v for k,v in f.to_dict().items() if k[:2]==(i,j)})
    assert at(1,2)==2*w*a*b*b/3
    p=(at(2,0)*inv-5*b*n)%cub
    assert p.derivative(11)==(w-3)*b
    # After b = gamma/a, division by b shifts all Laurent exponents by +1.
    exps={e[3]-e[4] for e in p.to_dict()}
    assert (min(exps),max(exps))==(-4,3)
    ends=lambda i:C.from_dict({e:v for e,v in p.to_dict().items() if e[3]-e[4]==i})
    assert ends(-4)==b**4*(-12*w*w+15*w-15)
    assert ends(3)==a**3*Q*Q*(-24*w*w+20*w)
    assert cub.gcd(-12*w*w+15*w-15).is_constant()
    assert cub.gcd(-24*w*w+20*w).is_constant()
    assert cub.gcd(w-3).is_constant()
    return C,n,p


def seventh_without_constant():
    from quartic_zero_quintic import native_support
    C,rows=native_support(include_tenth=True)
    e,p,r,g,j,B,A,Y30,Y29,Y27,h6,h5,h3,*_=C.gens()
    def head(row):
        result={}
        for m,c in row.to_dict().items():
            ht,pp,rr,gg,jj=m[:5]
            const=(5-ht-pp-2*(rr+gg+jj))//3
            if const==0 and 2*pp+6*rr+4*(gg+jj)>=13:
                assert m[:5]==(0,1,2,0,0)
                result[(0,)*5+m[5:]]=c
        return C.from_dict(result)
    f9,f7=head(rows[2]),head(rows[4])
    a,b=A-Y30/4,B-Y29/4
    k,l=(Y30-3*A)/2,(Y29-3*B)/2
    combined=b*f7-(b*A+a*B)*f9
    actual=(a*combined.derivative(10)+b*combined.derivative(11)
            +(l*a+k*b)*combined.derivative(12))/3
    assert actual==8*a*b*b
    print("Original seventh-minus-ninth nonconstant term: 8ab R^2.")


def leading_constant_columns():
    from quartic_singular_balanced import rows
    C,J,((A,B),(a,b))=rows(translated=False,raw_columns=True)
    w,iw,shift,u,v,P,Q,_,_=C.gens()
    cubic=16*w**3-20*w*w-5;z=C.constant(0)
    def eval_head(f):
        return f.compose(w,16*w*w/5-4*w,z,z,z,P,Q,a,b)%cubic
    k,l=P-3*a/2,Q-3*b/2
    chi=-15*a*b/2+P*B+Q*A-2*P*Q
    j6,j5,j3=J[6]-A*J[8],J[5]-B*J[8],J[3]-chi*J[8]
    gamma=-(2*w-1)*(4*w**3+5*w+5)*iw/4
    assert not eval_head(j6+2*a*gamma)
    assert not eval_head(j5+2*b*gamma)
    assert not eval_head(j3-k*j5-l*j6+16*a*b*gamma)


def main():
    seventh_without_constant()
    leading_constant_columns()
    C,n,f=at_origin()
    samples=[(1,10),(16,15)]  # columns a and S in the two published simple charts
    Y=[(13+7*i+3*i*i)%97 for i in range(33)]
    for a,S in samples:
        b=pow(a,-1,19)
        vals=[0,0,15,a,b,1,1]+[Y[i] for i in (28,26,25,24,23)]
        from math import prod
        def ev(poly):
            return sum(int(c.numerator)*pow(int(c.denominator),-1,19)*
                       prod(pow(z,j,19) for j,z in zip(e,vals)) for e,c in poly.to_dict().items())%19
        assert ev(f)==0 and (3*ev(n)*S-2*a*b)%19==0
        assert (a*ev(f.derivative(3))-b*ev(f.derivative(4)))%19
    print("The Laurent exponents are -3 and 4; the free Y23 slope is omega-3.")
    print("Both native mod-19 samples are simple roots of this same degree-seven level.")


if __name__=="__main__":
    main()
