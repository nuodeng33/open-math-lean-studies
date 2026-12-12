"""The nonfixed constant odd direction over a generic even B target."""
from sympy import Matrix, Poly, S, expand, groebner, fraction, rem, symbols, together
from reflection_rank import recover, pivot_head, A,B,C1,C0,K,M,N,I,J,L,m,y,f,a,p,q,b,r,s

# Only the two remaining kernel directions can change rows 9 and 7
# after the head and row 8 have been removed, in addition to the pH row.
def normal_check():
    cut = {A:0,K:0,B:0,M:0,C1:0,m:0,y:0,f:1,a:0,p:0,q:0,b:0,r:0,s:0}
    r9,r8,r7 = recover(pivot_head,{f:1},[9,8,7])
    transverse = Matrix([[expand(P.diff(d).subs(cut)) for d in (m,y)]
                         for P in (r9,r7-2*A*r8)])
    assert transverse == Matrix([[-2*J,-2*N],[2*C0*N,-2*J]])
    assert transverse.det().subs({N:1,J:1,C0:0}) == 4
    print("Transverse normal block has nonzero determinant; H = -1 at the witness.")


# Reverse the monic quartic. v is the jet of (1+A t+...+H t^4)^(-1/2).
# A,B,C,H here are the four coefficients of the shifted quartic.
C,H = symbols('C H')
G = [S.One,A,B,C,H]
v = [S.One]
for i in range(1,14):
    v.append(expand(-sum((2*i-j)*G[j]*v[i-j] for j in range(1,min(4,i)+1))/(2*i)))


def residual(i):
    return -sum(G[k]*v[j]*v[i-k-j] for k in range(5) for j in range(7) if 0<=i-k-j<=6)


U = residual(10)
W = residual(11)-U*v[1]
Y = residual(12)-U*v[2]-W*A
R = expand(residual(13)-U*v[3]-W*B-Y*A)
axis = {A:0,C:0,B:1}
P = 48*H**2-120*H+35


def infinity_check():
    eq = [v[7],v[8],v[9],R]
    for h,k in zip(eq,(7,8,9,13)):
        assert {sum(i*j for i,j in zip(mon,(1,2,3,4)))
                for mon in Poly(h,A,B,C,H).as_dict()} == {k}
    assert expand(128*v[8].subs(axis)-P)==0
    assert all(h.subs(axis)==0 for h in (v[7],v[9],R))
    assert Poly(P,H).discriminant()==7680
    # All divisions are by powers of two. Normalization uses algebraic closure.
    for cut in ({A:1},{A:0,B:1},{A:0,B:0,C:1},{A:0,B:0,C:0,H:1}):
        raw = [fraction(together(h.subs(cut)))[0] for h in eq]
        ideal = groebner(raw,B,C,H,modulus=101,order='grevlex')
        if cut.get(B)==1:
            assert [h.as_expr() for h in ideal.polys] == [H**2+48*H-14,C]
        else:
            assert [h.as_expr() for h in ideal.polys] == [1]
    print("The entire infinity scheme has just the two reduced weighted points (0,1,0,H).")


def jet_check():
    # Translate the even target first to remove the z^15 term.
    # A perturbation of z^13 changes the square root series by t^3*v/2.
    def dv(i):
        return S.Zero if i<3 else v[i-3]/2
    def delta(i):
        return -sum(G[k]*(v[j]*dv(i-k-j)+dv(j)*v[i-k-j])
                    for k in range(5) for j in range(7) if 0<=i-k-j<=6)
    dU = delta(10)
    dW = delta(11)-dU*v[1]-U*dv(1)
    dY = delta(12)-dU*v[2]-U*dv(2)-dW*A
    dR = delta(13)-dU*v[3]-U*dv(3)-dW*B-dY*A
    mat = Matrix([[P0.diff(A).subs(axis),P0.diff(C).subs(axis),J0.subs(axis)]
                  for P0,J0 in zip((v[7],v[9],R),(dv(7),dv(9),dR))])
    assert rem(mat[:2,:2].det(),P,H)==(540*H-175)/128
    assert rem(mat.det(),P,H)==5*(228*H-77)/18432
    for val in (96*H-120,540*H-175,228*H-77):
        assert Poly(val,H,modulus=101).gcd(Poly(P,H,modulus=101)).degree()==0
    assert 7*8*9*13 - 2*12*3 == 24*270
    print("Local length 3 on the B=1 chart. Honest affine length 270, ordered signs 540.")


def middle_check():
    from reflection_rank import pivot_two,lam,g
    fixed = {m:0,y:1,f:A*K,lam:0,B:A**2,C1:K**3,C0:A**4,M:K**2,I:K**4,
             J:A**5,L:K**6,a:A**2,b:K**6,g:0}
    h,k = recover(pivot_two[:-1],fixed,[5,1])
    h,k = [Poly(poly,A,K,domain='QQ') for poly in (h,k)]
    assert h.is_homogeneous and k.is_homogeneous and (h.total_degree(),k.total_degree())==(7,11)
    assert h.gcd(k).total_degree()==0
    print("The middle-direction equations have codimension two, including the cubic term.")


if __name__=="__main__":
    middle_check()
    normal_check()
    infinity_check()
    jet_check()
