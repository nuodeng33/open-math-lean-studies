# O8 — a 48-step weak return for the mixed length-five pair

At $L=5$ fix $0<\varepsilon<110/239$. Consider the mixed
negative-readout case with recurring fractions $1/2$ and $2/3$
from [the single-tie table](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).

**Obstruction.** For every sufficiently small positive step
there are balanced endpoints on the two prescribed rays with
positive overlap and $\|Q\|=O(\eta)$ for which the exact
endpoint derivatives of the analytic mask steps admit
$2^n$ distinct weak words of length $48n$ on one contracting
direction. Both readouts are strictly negative throughout
these linearized words. Only the symmetric gate at times
divisible by 48 needs the weak convention. In particular the
problem persists with a prescribed **periodic** second mask.

A weak word uses the strict side at nonzero signed gate
displacement and allows either side at zero. As in the
[trace example](TRACE-STRIP.md#5-persistence-for-exact-derivative-products-in-the-strip),
these are derivative products. This does not give a positive
basin, an actual nonlinear orbit, or a lower bound on the
number of strict trajectories.

## 1. Realizing the coefficients

Use $t=\eta\varepsilon/50$ and the two hidden rays
\[
  u=(48,-5,-16),\quad v=(118,-9,-25),\qquad
          X_1=(1,0,3),\quad X_2=(1,2,4).
\]
The $X_j$ are the only ties. All active or tied examples
are below the top coin. With the common weight removed the
three activation sums of products on the unscaled rays are
$2368,8546,39606$. Put $\chi^2=8546^2/(2368\cdot39606)$.
In units of $\varepsilon/50$ the oriented off gradients are
$(2,16,1),(0,25,-9)$, each orthogonal to its hidden ray.
Subtracting $\alpha_j X_j$, with $\alpha_1=1/2,\alpha_2=2/3$,
gives transverse vectors $w_j\perp X_j$. Write
\[
 b_1^2=\|w_1\|^2=517/2,\qquad b_2^2=\|w_2\|^2=2090/3,\qquad
       g^2=\|X_1\|^2/4=5/2,\quad \tau^2=\|X_2\|^2=21 .
\]
Choose constants and a positive variable $\kappa$ by
\[
 D=40,\qquad H=D-b_1^2/D=2683/80,\qquad
 J=\kappa^2/(\chi^2 H).
\]
Use the step-scaled limiting activation Gram
\[
 Q=\begin{pmatrix}t H&t^{3/2}\kappa\\
                 t^{3/2}\kappa&t^2 J\end{pmatrix}.
\]
Indeed its definition is $Q=(\eta/4)\sum\omega_i z_i z_i^\top$
on rectified gates. Scale the first ray by $\sqrt{2H/2368}$
and the second by $\sqrt{2tJ/39606}$. The correlation is $\chi$
and both factors are strictly positive. Both rays remain
balanced with exactly the stated strict and tied sets.

Write $U,V$ for the magnitudes in the negative readout
orientation, dividing the second by $\sqrt t$. If $\xi_1,\xi_2$
denote the physical hidden displacements, put
\[
 E=-w_1\cdot\xi_1,\quad F=-w_2\cdot\xi_2/\sqrt t,\qquad
 Y=\frac{X_1\cdot\xi_1}{2t g^2},\quad
 Z=\frac{X_2\cdot\xi_2}{t\sqrt t\,\tau^2}.
\]
The two hidden components orthogonal to these coordinates
can be set to zero. The exact [endpoint derivative](CONVERGENT-PAIR-CURVATURE.md#1-identities-at-a-convergent-endpoint)
in these variables for prescribed signs is
\[
 \begin{aligned}
 U'&=U-t(H U+E)-t^2\kappa V-t^2 g^2 sY,
   & E'&=E-t b_1^2 U, &Y'&=Y-s U,\\
 V'&=V-t(\kappa U+F)-t^2 J V+t^2\tau^2 cZ,
   & F'&=F-t b_2^2 V, &Z'&=Z+c V .
 \end{aligned}                                                   \tag{1}
\]
Here $s$ is the sign of $Y$, and $c=2/3$ for $Z<0$ or
$-1/3$ for $Z>0$. The formula is polynomial in the variables
including $t,\kappa$ after the scaling. We use its extension
to $t=0$ to solve the finite return equations.

## 2. The prescribed word and the five regular equations

Form sign lists $W_1=(+1)$, $W_{2N}=(W_N,-W_N)$. Prescribe
48 successive first signs and second coefficients by
\[
        (W_{16},-W_{16},-W_{16}),\qquad
            (2/3,-1/3,-1/3)\text{ repeated sixteen times}.
\]
Temporarily drop sign guards. At time zero take $U=1,Y=0$
and leave $E,V,F,Z$ free. With $r=1-48t\lambda$ impose
\[
     \frac{(U,E,V,F,Z)_{48}-r(U,E,V,F,Z)_0}{48t}=0.              \tag{2}
\]
The numerator vanishes identically at $t=0$ by the zero
coefficient sum, so (2) extends analytically. Its equations
there are
\[
 \lambda-H-E=0,\quad \lambda E-b_1^2=0,\quad
 \lambda V-\kappa-F=0,\quad \lambda F-b_2^2 V=0,\quad
               \lambda Z+(\kappa+F)/3=0.
\]
For the last equation use
$V_i=V-it(\kappa+F)+O(t^2)$ and $\sum_{i=0}^{47}i c_i=-16$.
Choose the solution
\[
   \lambda=D,\quad E=b_1^2/D,\quad
   V=V_*=\frac{\kappa}{D-b_2^2/D}=\frac{12\kappa}{271},
       \qquad F=b_2^2 V_*/D,\qquad Z=-V_*/3 .
\]
The Jacobian in $\lambda,E,V,F,Z$ is block lower triangular
with diagonal determinants $D+b_1^2/D$, $D^2-b_2^2$ and $D$.
The analytic implicit function theorem gives these variables
as analytic functions of $(t,\kappa)$ near zero and any fixed
positive base value of $\kappa$. All expansions below concern
this solution. In particular the first four coordinates
at step $i$ equal their initial values times $1-iDt$ up
to $O(t^2)$ on this finite word.

## 3. The remaining equation at fourth order

Let $i$ denote physical time starting at zero. On all 48
steps the second normal has leading normalized positions
\[
             Z_i/V_i=(-1/3,1/3,0)_{i\bmod3}+O(t).
\]
In particular the expansion of $V_i$ through degree two is
\[
   V_i=V_*+t P_1(i)+t^2\big(P_2(i)+
                (7/3)V_*\mathbf1_{\{i\equiv0\bmod3\}}\big)
                  +O(t^3),                                     \tag{3}
\]
where $P_j$ are polynomials of degree at most $j$ with
coefficients depending on $\kappa$. Indeed in the second
readout increment the terms other than $t^2\tau^2 c Z$
have degree-two coefficient affine in $i$. The three
$c_i Z_i/V_*$ at leading order are $(-2, -1,0)/9$.
After subtracting their mean and multiplying by $21$ this
is the forward difference of the periodic list $(7/3,0,0)$.

For a signed block $\sigma W_N$ beginning at $a$, write
\[
             T_N(a)=\sum_{i=0}^{N-1}(W_N)_i U_{a+i}.
\]
The normal displacement across it is $-\sigma T_N(a)$.
To evaluate the three length-16 translations, the needed
finite polynomial identities are recorded here. For $N=2^j$
through $16$, write $w_i=(W_N)_i$ and compute
\[
 \begin{split}
   u'&=u-t(Hu+e)+t^2g^2 w_i C+t^2 R_i,\\
   e'&=e-t b_1^2 u,\qquad C'=C+w_i u .
 \end{split}                                                     \tag{4}
\]
This is the first-row calculation with
$C=-\sigma Y$, $R_i=-\kappa V_{a+i}$.
The output $\sum_{i<N} w_i u_i$ is linear in initial
$u,e,C$ and the supplied $R_i$.

* For $C_0=0$, arbitrary initial $u,e$, and $R_i=0$, coefficients
  below degree $j$ vanish. For $(u_0,e_0)=(1,b_1^2/D)$ the
  degree-$j$ coefficients in increasing $N$ are
  $1,40,3200,512000,163840000$.
* With zero initial state, $R_i=t^k i^m$ for $0\le m\le k\le2$
  gives zero coefficients through degree $j$.
* At $N=16$ with zero initial state, the input
  $R_i=t^2\mathbf1_{\{i\equiv m\bmod3\}}$
  contributes respectively $-3,0,3$ to the fourth
  coefficient for $m=0,1,2$, with lower coefficients zero.

These assertions follow by (4) in the polynomial ring modulo
$t^5$. Exact reproduction code is given below. An initial
$C_0$ of order $O(t^j)$ costs only $O(t^{j+2})$ in this output
by the factor $t^2$.

Put $H_*=163840000=64D^4$. Equations (3)–(4) give
\[
  \begin{pmatrix}T_{16}(0)\\T_{16}(16)\\T_{16}(32)\end{pmatrix}
   = t^4\begin{pmatrix}H_*+7\kappa V_*\\
                         H_*-7\kappa V_*\\ H_*\end{pmatrix}
      +O(t^5).                                                  \tag{5}
\]
Indeed the local indices of the exceptional residue in (3)
are $0,2,1$ respectively. The first translation is $O(t^4)$
so the next block starts at $Y=O(t^4)$, and the same applies
at the third start. This justifies taking $C_0=0$ for the
displayed orders on all three blocks.

Thus the remaining equation $Y_{48}=0$ can be divided by
$t^4$ analytically. At $t=0$ the resulting equation is
\[
                 H_*-14\kappa V_*
                    =H_*-(168/271)\kappa^2=0 .
\]
It has a simple root $\kappa_0=\sqrt{271H_*/168}>0$.
The implicit function theorem gives $\kappa(t)>0$ for all
sufficiently small $t>0$. We now have an exact eigenvector
of the prescribed product with $0<r=1-48Dt+O(t^2)<1$.
Although $\kappa_0$ is large, it is fixed as $t\to0$.

## 4. The sign guards

Both readouts have the required strict sign since their
oriented leading values are $1,V_*>0$. By (5), at the second
and third length-16 starts the first normal has leading
values $-3H_*t^4/2$ and $-H_*t^4$ respectively. In the first
block the initial value is exactly zero. Inside any such
block all signs are strict. To see this, suppose a block
$\sigma W_{2N}$ has initial magnitude $O(t^{j+1})$ with
the prescribed sign or zero, $N=2^j\le8$. Its first half
has $T_N=C_N t^j+O(t^{j+1})$ with $C_N>0$ from §3. Indeed
(3) and (4) apply at any subblock start, and the periodic
part in (3) first contributes at degree four. Thus the
second half starts with strict opposite sign and magnitude
$O(t^j)$. Recurse on the two halves down to single steps.
This proves all first-row tests apart from the admitted
initial tie.

For the second row only times $i\equiv2\bmod3$ require a
further term. Use $x=Z/V$. The ratio in (1) has the form
\[
        V'/V=1-tD+t^2(L_0+\tau^2 c x)+O(t^3)
\]
with $L_0$ common to the 48 steps, because $U,V,F$ all
have the same first-order relative change by §2. Put
$x'= (x+c)/(V'/V)$. At the starts $i\equiv2\bmod3$ we
have $x=O(t)$ and the prescribed coefficients are now
$(-1,2,-1)/3$. Three iterations give
\[
     x_{i+3}=x_i+3Dt x_i+
            t^2(-D^2/3+2\tau^2/27)+O(t^3).                    \tag{6}
\]
In fact the unperturbed positions starting at zero are
$0,-1/3,1/3,0$. The post-step positions sum to zero, so
the common $L_0$ term cancels. The affine second-order
sum is $-D^2/3$, and the weighted product sum of
$c_i x_i x_{i+1}$ on these unperturbed positions is $-2/27$.
The prescribed orbit extends by the product eigenvalue
through the next word and $x_{50}=x_2$. Summing (6) over
16 triples, whose starts differ by $O(t^2)$, gives
\[
          x_i=t\,\frac{D^2/3-2\tau^2/27}{3D}+O(t^2)>0
                           \qquad (i\equiv2\bmod3).
\]
This verifies the remaining signs, without assuming the
prescribed word was admissible in deriving the expansions.

Negating every $s$ and $Y$ preserves (1) with all other
coordinates unchanged. Since $Y$ starts and ends at zero,
the first-row word and its complement give the same
ending vector. Thus one can concatenate either independently
at every return. Their rate per physical step is at least
$(\log 2)/48$ while the decay exponent per step tends to
zero. In particular $2r^4>1$ for small $t$. Multiplying the
full weak word count by the customary four-constraint tube
volume at this rate cannot prove nullity. A sharper argument
would need restrictions beyond these weak derivative words.

## Exact coefficient replay

The following Python code checks the finite identities of §3
using ordinary rational arithmetic. The argument for the
analytic family and all sufficiently small steps is above.

```python
from fractions import Fraction as Q

D, a, b, g2 = 40, Q(517, 2), Q(2090, 3), Q(5, 2)
H = D - a / D
assert 1 / (D - b / D) == Q(12, 271)

def response(w, u=0, e=0, R=lambda i, j: 0):
    # Each list gives coefficients in increasing powers of t.
    U, E = [u] + [0]*4, [e] + [0]*4
    C, T = [0]*5, [0]*5
    for i, s in enumerate(w):
        for j in range(4, -1, -1):
            T[j] += s * U[j]
            C[j] += s * U[j]
            if j >= 2:
                U[j] += g2 * s * C[j-2] + R(i, j-2)
            if j >= 1:
                E[j] -= a * U[j-1]
                U[j] -= H * U[j-1] + E[j-1]
    return T

w = [1]
for j, target in enumerate((1, 40, 3200, 512000, 163840000)):
    assert not any(response(w, 1, 0)[:j])
    assert not any(response(w, 0, 1)[:j])
    assert response(w, 1, a / D)[j] == target
    for k in range(3):
        for m in range(k+1):
            out = response(w, R=lambda i, n: i**m if n == k else 0)
            assert not any(out[:j+1])
    if j == 4:
        for m, expected in enumerate((-3, 0, 3)):
            out = response(w, R=lambda i, n: int(n == 2 and i % 3 == m))
            assert out == [0, 0, 0, 0, expected]
    w = w + [-s for s in w]
print("All dyadic coefficient checks passed")
```
