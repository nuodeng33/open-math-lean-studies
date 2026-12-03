"""Two further weighted slots and the constant quadratic obstruction at l=0."""
from flint import fmpq_mpoly_ctx
from quartic_linear_head_weighted import rows


def main():
    R,fs=rows()
    wt=(3,1,2,3,5,2,6)
    assert [{sum(int(k[i])*v for i,v in enumerate(wt))%5 for k in f.to_dict()} for f in fs]==[{4},{1},{3},{0},{2},{4}]
    C=fmpq_mpoly_ctx.get(('t','p','r','b','j','z','B','A','k','C3','C6','D7','chi','Y27','Y25','Y26','Y28','Y23'))
    t,p,r,b,j,z,B,A,k,K3,K6,D7,chi,H,Y25,Y26,Y28,Y23=C.gens()
    zero,one=C.constant(0),C.constant(1);S=2*k+3*A
    Y={30:S,29:3*B,28:Y28,27:H,26:Y26,25:Y25,23:Y23}
    args=[t,p,r,b,zero,j,z,B,A,K6,K3,D7,chi]+[Y.get(i,zero) for i in range(3,31)]
    def lead(f,d):
        return R.from_dict({m:v for m,v in f.to_dict().items() if sum(int(m[i])*h for i,h in enumerate(wt))==d}).compose(*args,ctx=C)
    f3,f5,f7,f9,f11,f6=[lead(f,n) for f,n in zip(fs,[4,6,3,5,2,4])]
    J=3*B*p*p/2
    # b may have a denominator B. Encode the h7 constant driving term
    # by k+delta and verify the identity before substituting the true head.
    H0=6*A*B+9*B*k;D70=2*B*k
    H1=H0+3*D7;D71=D70+D7
    def at(f,bb):
        return f.compose(t,p,r,bb,J,z,B,A,k,K3,K6,D71,chi,H1,Y25,Y26,Y28,Y23)
    beta=3*p*r+p**3/2+k*t/2
    assert at(f7,beta)==0 and at(f11,beta)==0
    assert at(f3,beta)==5*B*p*p*(p*p-3*r)-3*p*t*(K3-chi)
    assert at(f6,beta)==-3*(r+p*p)**2-3*p*t*(K6-A)
    def pure(f,n):
        g=R.from_dict({m:v for m,v in f.to_dict().items()
                       if not any(m[i] for i in (1,2,4,5)) and m[0]+m[3]+2*m[6]==n})
        vals=[one,zero,zero,k/2,zero,zero,z,B,A,A,B*k,D70,B*k]
        ys={**Y,27:H0}
        return g.compose(*(vals+[ys.get(i,zero) for i in range(3,31)]),ctx=C)
    Z=(6*A*A*B-3*A*B*k-3*B*Y28-3*B*k*k+Y25)/3
    assert pure(fs[1],2)==3*(Z-z)
    def zsub(f):return f.compose(t,p,r,b,j,Z,B,A,k,K3,K6,D7,chi,H,Y25,Y26,Y28,Y23)
    term6=zsub(pure(fs[5],3));term3=zsub(pure(fs[0],3))
    # At l=h=0, q terms cancel in D6-AD8, D5-BD8, D3-chi D8.
    # Include the finite residue (h*s)/2 when restoring the third slot.
    U,V=K6,K3
    target=[one,zero,S,3*B,Y28,H0,Y26,Y25,zero,Y23]
    def head(c2,c1):
        c=[one,zero,A,B,zero,B*k,c2,c1,zero,zero];q=[];wm=[];tau=[]
        for n in range(10):
            q.append(target[n]-sum((q[n-i]*c[i] for i in range(1,n+1)),zero))
            wm.append(one if n==0 else (q[n]-sum((wm[n-i]*wm[i] for i in range(1,n)),zero))/2)
            tau.append(wm[n]-sum((tau[n-i]*c[i] for i in range(1,n+1)),zero))
        return wm,tau
    wm,tt=head(zero,zero);wm,tt=head(2*(tt[6]-U)/3,2*(tt[7]-V)/3)
    cn=tt[9]+(A-k)*V+B*U
    assert wm[7]-B*wm[4]-Z==V/3
    assert term6-3*(wm[6]-A*wm[4])==-U
    assert term3-3*(wm[9]-B*k*wm[4])==-cn-k*V
    assert term3-3*(wm[9]-B*k*wm[4]-2*cn/3)==cn-k*V
    print("After the four unit pivots the t³ coefficients are -T6 and n-k*T5; the quadratic head forces T5=0.")
    print("The true angle D4/D8² satisfies 3R²-9R+8, with (6R-9)²=-15.")


if __name__=='__main__':main()
