"""High Laurent coefficients on the two finite heads of the tilted ninth pencil."""
from flint import fmpq, fmpq_mpoly_ctx


def calculate(parallel):
    ring=fmpq_mpoly_ctx.get(('A','nu','s','T6','T5')+tuple(f'P{i}' for i in range(2,14)))
    A,nu,s,t6,t5,*ys=ring.gens()
    one,zero=ring.constant(1),ring.constant(0)
    target=[one,zero,*ys]  # P_j = Y_{32-j}
    B=-nu*A if parallel else ys[1]/3
    P,Q=target[2]/8,target[3]/8
    chi=(target[5]-56*P*Q)/3+5*(A-2*P)*(B-2*Q)/2+P*B+Q*A-2*P*Q
    k=(target[2]-3*A)/2;l=(target[3]-3*B)/2
    h=chi-A*l-B*k+2*k*l
    C=[one,zero,A,B,s,chi,zero,zero]+[zero]*6

    def quotient(F,G):
        q=[one]
        for i in range(1,14):
            q.append(F[i]-sum((q[i-j]*G[j] for j in range(1,i+1)),zero))
        return q

    def coefficients():
        ratio=quotient(target,C)
        root=[one]
        for i in range(1,14):
            root.append((ratio[i]-sum((root[j]*root[i-j] for j in range(1,i)),zero))/2)
        return root,quotient(root,C)

    _,tau=coefficients()
    C[6]=2*(tau[6]-t6)/3
    _,tau=coefficients()
    C[7]=2*(tau[7]-t5)/3
    root,tau=coefficients()
    assert tau[6]==t6 and tau[7]==t5
    n=tau[9]+(A-k)*t5+(B-l)*t6-3*h*s/2
    assert all(n.degrees()[j]==0 for j in (2,3,4))
    W0=root[13].subs({2:0,3:0,4:0})
    assert root[13]==W0+t6*t5/3-n*s/2-3*h*s**2/8
    poly=6*h*W0+n**2
    def leading(z):
        m=z.degrees()[0]
        return ring.from_dict({(0,)+idx[1:]:c for idx,c in z.to_dict().items() if idx[0]==m})
    assert n.derivative(12)==ring.constant(fmpq(1,2))  # P_9 = Y23
    assert poly.derivative(16)==3*h                  # P_13 = Y19
    if parallel:
        assert h.degrees()[0]==2 and poly.degrees()[0]==8
        assert leading(poly)==715*nu**2/16
        ratio=chi+2*nu*A**2+nu**3*A
        assert ratio.degrees()[0]==2 and leading(ratio)==-nu/2
        assert ratio.derivative(8)==one/3            # P_5 = Y27
        assert (2*l-B)+nu*(2*k-A)==target[3]+nu*target[2]
    else:
        assert not l and h.degrees()[0]==1 and poly.degrees()[0]==6
        assert leading(poly)==35*target[3]**2/288
        values=[0,3,0,0,3,0,0,-1,0,0,0,0]
        assert poly.subs({i+5:value for i,value in enumerate(values)})==35*A**6/32-5*A**3/4+1
    return poly.degrees()[0]


if __name__=="__main__":
    assert [calculate(True),calculate(False)]==[8,6]
    print("Exact residue degrees 8, 6 and the independent quadratic ratio obstruction.")
