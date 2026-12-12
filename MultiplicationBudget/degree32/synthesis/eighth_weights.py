"""One weighted specialization of the actual B model, without roots of the scale."""
from quarter_jet import coeffs,one,add,mul,scale,at,forward,jac
from sympy import symbols, expand

W=(0,3,1,3,1,4,2,2)
W0=(2,1,3,2,1,1,3,2,5,4,6,8,7)
W1=(1,2,1,2,3,3,5,8)
src=[4*i-j for j,group in enumerate((W0,W1,W1,(2,3))) for i in group]
dst=[4*i-j for j,group in enumerate(([8,7,6,5,4,3,2,1],)*3+([8,7,6,5,4,3,2],)) for i in group]
assert len(src)==len(dst)==31

def signed(d):
    j=(-d)%4
    return ((d+j)//4+int(j in (2,3)))%2

def true_value(xs):
    C,D,a,U,V,b,R=coeffs(xs)
    C1,D1,u1,v1,r1=one(xs[13:21])
    C2,D2,u2,v2,r2=one(xs[21:29])
    h,w=xs[29:31]
    sigma=C1[1]*D2[2]+C2[1]*D1[2]-2*C1[1]*C2[1]
    def parts(B,I,J,K=()):
        return [at((B,I,J,K)[i%4],i//4) for i in range(4*len(B)-3)]
    CC=parts(C,C1,C2,[h])
    DD=parts(D,D1,D2,[w,h+sigma])
    UU=parts(U,[u1],[u2])
    VV=parts(V,[v1],[v2])
    RR=parts(R,[r1],[r2])
    Q=add(mul(CC,add(DD,scale(CC,a),UU)),VV)
    return add(mul(DD,Q),scale(CC,b),RR)

def compare(xs):
    s=symbols('s')
    direct=true_value([x*s**W[d%8] for x,d in zip(xs,src)])
    mixed=forward([x*s**signed(d) for x,d in zip(xs,src)])
    for i in range(33):
        val=expand(direct[i])
        wt=W[(32-i)%8]
        assert all(val.coeff(s,j)==0 for j in range(wt))
        other=expand(at(mixed[i%4],i//4))
        assert val.coeff(s,wt)==other.coeff(s,signed(32-i))
    return 33

def main():
    assert [signed(i) for i in range(8)]==[0,0,0,1,1,1,1,0]
    bits=[next((i,j,k) for i in (0,1) for j in (0,1) for k in (0,1)
               if (7*i+2*j+4*k)%8==d) for d in range(8)]
    assert [2*i+j+k for i,j,k in bits]==list(W)
    for i in range(8):
        for j in range(8):
            gap=W[i]+W[j]-W[(i+j)%8]
            assert gap>=0 and ((gap==0)==all(not (a and b) for a,b in zip(bits[i],bits[j])))
    assert sum(signed(i) for i in src)==sum(signed(i) for i in dst)==16
    fixed=[i+1 if not signed(d) else 0 for i,d in enumerate(src)]
    assert jac(fixed,101)[0]==20
    assert compare(list(range(1,32)))==33
    assert compare([i*i-7*i-9 for i in range(1,32)])==33
    assert compare(symbols('x0:31'))==33
    print("One-step limit: 64 products checked; 33 universal slots and two samples agree with the balanced normal map.")

if __name__=='__main__':
    main()
