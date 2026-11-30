# A 27-branch certificate at infinity for the centered square16 chart

Over an algebraic closure of the generic characteristic-zero parameter field, the chart below has **exactly 27 regular branches**. The squared leading half-difference coordinate K has order two on each. The degree-five residual has a finite limit, and the 27 limits are generically distinct.

## Run the verifier

Use Python 3.12 and python-flint 0.9.0. From this directory run

    python -m pip install -r requirements.txt
    python -B verify.py

The last line should be PASS. The verifier reads the bundled data and reports to standard output. It requires neither Sage, Singular, Gfan nor a project checkout. Leave assertions enabled.

## Chart and hypotheses

Write the centered monic degree-32 target as $P=S^2+R$, with $S$ the monic polynomial part of $\sqrt P$ at infinity, $S_{15}=0$, and $\deg R\le15$. Subscripts denote coefficients of powers of the input $x$. The square16 program has two monic terminal factors of degree 16, with midpoint $F$ and half-difference $H$. Write $h=[x^{12}]H$ and $K=h^2$. We work in the unordered source chart. Fix the quartic head $a$ and generic target data through the degree-six residual. The quartic's linear head $b$ is the moving parameter.

Put $y=x^4+a x^2+b x$, $D=\operatorname{quo}(S,y)$ and $Z=\operatorname{quo}(S,y^2)$, using monic polynomial division. Suppress the entries of $D,Z$ of degrees 4, 2, 1 and 0. Put $p=S_{14}-4a$, $q=S_{13}-4b$, $\eta=R_{15}/2$. In the elliptic reduction $V=K\gamma$, where $\gamma$ is the octic coefficient in $H/h$. If $c_6,c_5$ are the two octic heads and $k$ the scalar quartic shift, set $u=V(c_6-Z_6)$, $w=V(c_5-Z_5)$, $l=Kk-V$, $g=K^2q_4$, where $q_4$ is the free quartic coefficient of $H/h$ in the indicated rebased registers. The native equations are given in [model.py](model.py); [polynomial.py](polynomial.py) specifies the coefficient arithmetic.

Set $t=1/(b-S_{13}/4)$. The chart substitutes

$$
K=t^2\kappa,\qquad u+KD_6=tU,\qquad w-ql/2=tW,\qquad l=tL,\qquad g=t^3G.
$$

The five angular parameters have finite limits, $\kappa,L$ are nonzero, and $p\ne0$. The shifted source variable named b in model.py is $b-S_{13}/4$ and is replaced by $t^{-1}$. The variables K, l, invK in [series.py](series.py) denote $\kappa,L,\kappa^{-1}$. The stored R5 value is the native residual at the prescribed sample target. The restored target coefficient is the sample's $R_5$ minus this residual.

## Proof and checks

1. **Triangular lifting.** Divide the six substituted rows by their respective common powers $t^1,t^3,t^2,t^2,t^3,t^3$. At $t=0$, the rows indexed 2, 0, 1 (zero-based) successively solve for $U,W,G$, with respective slopes $-2\kappa^2,-2\kappa,-2\kappa$. They give formal series over the coefficient ring localized at $\kappa$. On that solution, the other three rows vanish in orders zero and one. For their second coefficients $A,B,C$, the verification gives $C=-2B$ identically in $\kappa,L$. The two remaining angular equations are $A=B=0$.

2. **Upper bound.** The verifier computes the two universal Newton polygons and their Minkowski sum by exact integer arithmetic. The mixed volume is 32, using the Euclidean area of the Minkowski sum minus the two individual areas. At $\kappa=0,\ L_0=-R_{15}/p$, both cleared polynomials vanish and the second one's derivative in $L$ is $2(4a-S_{14})L_0^7\ne0$. [contact.py](contact.py) solves this equation near that boundary point and proves the first vanishes through order four on its solution. The rational witness has nonzero resultant, excluding a generic common component. The local intersection multiplicity on the $\kappa=0$ toric divisor is therefore at least five. A general coefficient perturbation moves at least five roots into the torus near this point. Bernstein's bound leaves at most $32-5=27$ isolated torus roots. The theorem used is D. N. Bernstein, *The number of roots of a system of equations*, Functional Analysis and Its Applications 9 (1975), 183–185.

3. **Matching lower bound.** At the [rational sample](data/sample.json), the resultant in $L$ is a nonzero scalar times $\kappa^{29} h(\kappa)$, with $h$ squarefree and irreducible of degree 27. In $\mathbb Q[\kappa]/h$ the verifier checks the stored $L$, both angular equations, nonvanishing of $\kappa,L$, and invertibility of their two-by-two Jacobian. These 27 simple points persist generically. The triangular rows then lift each to a regular branch. The native reconstruction guards $d_G,\Delta,\Psi$ have respective leading coefficients $-\kappa/L,-\kappa/L,-\kappa^2/L^2$ after multiplication by $t^2,t^2,t^4$, and $tT$ tends to $-3p$, where $T$ is the $x^{-1}$ coefficient of $S/y^3$. Because $t$ is the reciprocal of a rational source coordinate and $\kappa$ is a unit, $K$ has order exactly two on each branch.

4. **Finite fifth residual.** As $C+2B=0$ identically in $\kappa,L$, the order-three coefficient of the same row combination determines the limiting fifth residual without differentiating the moving $\kappa,L$. Its native normalization is $-2\kappa^4$. The verifier reproduces this element in the rational degree-27 algebra. Reducing modulo 65521 matches both $\kappa$ and the fifth residual in the three supplied residue fields of degrees 2, 12, 13. Their moduli are pairwise coprime and irreducible, and the residual equals their respective primitive coordinate. This verifies distinctness of all 27 fifth residual values at the witness and consequently at the generic point.

The result counts this chart. Other scales at infinity, the full exchange degree, and real density remain outside its scope. A simple pole of the degree-three residual was found separately at one modular target. Its generic characteristic-zero order is outside this certificate.

## Data and provenance

- [sample.json](data/sample.json) contains all 17 coefficients of $S$ and 16 of $R$ in increasing powers of $x$. The witness uses $a=2$.
- [regular-27.json](data/regular-27.json) contains the exact rational certificate. Its polynomials in $\kappa$ have coefficients in increasing order.
- [base-contact.json](data/base-contact.json) records the four universal vanishing checks and the nonzero boundary slope.
- [modular-places.json](data/modular-places.json) contains the prime, the three comparison moduli in the residual coordinate, and the respective values of $K/t^2$. Those entries were extracted from the earlier modular graph calculation. The characteristic-zero upper and lower bounds are obtained before this comparison.
- [SHA256SUMS](SHA256SUMS) identifies every other file in the package.
