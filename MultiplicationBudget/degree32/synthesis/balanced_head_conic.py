"""Exact homogeneous high-coefficient obstruction at a balanced octic head."""
from flint import fmpq_mpoly_ctx


def main():
    C=fmpq_mpoly_ctx.get(('A','B','s','c2','c1'))
    A,B,s,c2,c1=C.gens()
    zero,one=C.constant(0),C.constant(1)
    k,l=-3*A/2,-3*B/2
    chi=5*A*B/2
    h=chi-A*l-B*k+2*k*l
    assert h==10*A*B and 2*(2*k-A)*(2*l-B)==32*A*B
    c={2:A,3:B,4:s,5:chi,6:c2,7:c1}
    inv,W,T=[one],[one],[one]
    for j in range(1,14):
        inv.append(-sum((m*inv[j-i] for i,m in c.items() if i<=j),zero))
        W.append((inv[j]-sum((W[i]*W[j-i] for i in range(1,j)),zero))/2)
        T.append(W[j]-sum((m*T[j-i] for i,m in c.items() if i<=j),zero))
    t6,t5,t3=T[6],T[7],T[9]+A*T[7]+B*T[6]
    args=[A,B,s,(t6+3*c2/2)*2/3,(t5+3*c1/2)*2/3]
    assert t6.compose(*args)==0 and t5.compose(*args)==0
    third=t3.compose(*args)
    assert third==-5*A**3*B+15*A*B*s+5*B**3/2
    # Invert only A in this last evaluation; use a cleared substitution.
    numerator=2*A**3-B**2
    denominator=6*A
    f=W[13].compose(*args);degree=f.degrees()[2]
    val=zero
    for mon,co in f.to_dict().items():
        e=list(mon);j=e[2];e[2]=0
        val+=C.from_dict({tuple(e):co})*numerator**j*denominator**(degree-j)
    cubic=143*A**6-440*A**3*B**2+20*B**4
    assert 192*A*val==B*cubic*denominator**degree
    assert 2277%5!=0 and pow((-3)%5,2,5)==4
    print("h=10AB, 2KL=32AB. T6=T5=T3=0 gives 192 A W[-1]=B(143 A^6-440 A^3 B^2+20 B^4).")
    print("Constant conic (B^2/A^3-11)^2+3(4q/A^2)^2=2277/20, non-norm at 5.")


if __name__=='__main__':
    main()
