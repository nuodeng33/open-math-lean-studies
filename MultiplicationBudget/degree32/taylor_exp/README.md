# Six real products for the degree-32 Taylor polynomial of the exponential

Let (T_{32}(x)=\sum_{k=0}^{32}x^k/k!). In a straight-line program starting from (1,x), with arbitrary real linear combinations free, the minimum number of nonscalar multiplications for exact evaluation of (T_{32}) is **six**. Substitution of a real square matrix for (x) gives the same six matrix products in every dimension.

Jarlebring and Lorentzon report a complex degree-32 Taylor scheme and a real degree-30 scheme in Section 5.3. The certificate here establishes exact real representability for the specified degree-32 polynomial. The question of dense same-degree coverage for every real degree-32 polynomial in MF-25 remains open. [Original paper](https://doi.org/10.1137/25M1779036)

## The real circuit

Set (q(x)=32!\,T_{32}(24x-1)/24^{32}). It is centered and monic. The six gates use operand degrees (1+1,2+2,4+4,4+8,8+12,12+20), where (a+b) denotes multiplication of polynomials of degrees (a,b).

The certificate stores the 35 raw weight numerators and a preconditioner on the 33 active weights. All dyadics use denominator (2^{80}). On a source cube of radius (2^{-42}), integer interval bounds verify a contraction for every coefficient vector in the certified target cube. The exact coefficients of (q) lie in this cube. The fixed point provides real circuit weights giving exact equality of all 33 coefficients. To evaluate the original polynomial, supply ((x+1)/24) as the input and multiply the output by (24^{32}/32!). Both transformations are free in this cost model. Numerical stability in floating-point matrix arithmetic is a separate question.

## The lower bound

Five products reaching degree 32 must attain the degree maximum at each gate. The successive pivot degrees are (2,4,8,16,32). At the last gate the monic degree-16 operands differ by a polynomial (2H) of degree at most 8. Completing the square and absorbing a multiple of the degree-16 pivot expresses the target as (M^2-H^2+L), with (M) monic of degree 16 and (deg L\le8). Centering forces the subleading coefficients of all the monic pivots from degree 4 onward to vanish, since that coefficient doubles at each later gate. Consequently (H^2) has zero degree-15 coefficient. A scalar adjustment to (M) removes the degree-16 error and leaves a square error of degree at most 14.

Equivalently the coefficient of (x^{-1}) in the monic Laurent square root of (q) at infinity would have to vanish. For the exact Taylor target it is (-4514400312954241/277326388342554624). The Lean proof checks the equivalent polynomial obstruction by exact rational coefficient arithmetic.

## Verification

From the repository root, run `python3 MultiplicationBudget/degree32/taylor_exp/verify.py` for a standard-library arithmetic replay. In `MatrixFormal`, run `lake build MatrixCertificates.Taylor32Cost` with the pinned toolchain. The theorem `MultiplicationBudget.Taylor32.exact_cost` gives both the six-gate program and the lower bound for every program in the stated model. [Lean theorem](../../../MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [Certificate](certificate.json)
