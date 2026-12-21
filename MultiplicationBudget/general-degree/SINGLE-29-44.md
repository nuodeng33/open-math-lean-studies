# Which two coefficient changes suffice after fixing five products at 44?

Use the real centered monic model and the fixed fifth space of
[FIFTH-MARK](FIFTH-MARK.md). The three relevant entries here are
$$
                              30,\quad29,\quad27 .
$$
Row 28 may always be prescribed independently.

**Two entries suffice.** For each general real fifth space, fix
*any* compatible upper target through row 31 passing the real
quadratic test of FIFTH-MARK (6), including equality in its
discriminant test. Choose either real root. Prescribe any one
of the three entries above, and prescribe rows 28 and 26 through
24 arbitrarily. By choosing the other two entries there is a
real seven-product output matching this entire block. The two
product positions can be taken finite and distinct. Under the
explicit nonzero determinant in §2 the arbitrary prescription
extends through row 18.

For just the pair $29,27$ the conclusion through row 24 holds
for **every** first state with $H_6-2d\ne0$ if the degree-20
product position is allowed too. Section 3 describes the
remaining exceptional case.

**One entry can fail in all three ways at once.** There is a
nonempty real open set of states and compatible targets on
which the quadratic has two distinct real roots and both
determinants are nonzero, yet *each* choice of a single
entry from the three fails. This allows an arbitrary change
of row 28 as well and only asks to match through row 27.
It rules out **every** continuation of the given fifth space
by two products, including serial products and a genuine product
at infinity. These open failures already occur for upper targets
coming from the real degree-32 continuation $Z=SP$ by
$Y=[\sqrt{Z^3/S}]_+$. The open statement applies also to
independent perturbations of the compatible target.

Section 8 gives the same open failure simultaneously for any
prescribed finite list of one-dimensional directions in the
three entries, even when the directions mix them.

See [the geometric tail theorem](GEOMETRIC-TAIL-44.md) for the effect
of imposing the full geometric constraint at row 17.

The fifth space is fixed throughout each test. These results
do not assert an open gap after allowing the first five products
to change.

## 1. The three coordinates of the remaining test

Put
$$
 \begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+\cdots,\quad T=HL,\\
 U=u-2d,\quad J=v-2e,\qquad h=\operatorname{res}(H/L)\ne0,\qquad
 V_8=E+\langle H\rangle,\quad V=V_8+\langle T\rangle .
 \end{gathered}
$$
Fix a genuine product $P=M^2-D^2$ modulo $V$, with
$$
         M\in T+V_8,\qquad D=qH+fL+mX^2+nX .
$$
The real pair of factors gives these expressions by taking
their half sum and half difference. A constant in $D$ can be
removed modulo $V$. Use the representative with the displayed
equality. The fifth space is $V+\langle P\rangle$.

The compatible upper target has the three prescribed logarithmic
drops $[Y]=4[H]+3[L]$ from FIFTH-MARK. Form its quadratic
$$
 r_0-r_1 b+2h b^2,\qquad
 r_0=\operatorname{res}(Y/(HP)),\quad
 r_1=\operatorname{res}(Y^2/(HP^3)).                                \tag{1}
$$
For a real root $b$, let $C$ be the monic degree-20 Laurent
solution of $C(P+bC)=Y$ and put $G=[C]_+$. We may complete
any partial target arbitrarily when using this formula.
Then $G\in V^2$ and the class of $G$ modulo $V$ uses only
rows through 27, by FIFTH-MARK §§1–2. Write
$$
     G=TR+N\bmod V,\qquad R=H+rL+gX^2+jX,\qquad
                    K=MR-G\bmod V .
$$
Both $N,K$ have six coordinates in the ordered basis
$$
                 H^2,\ HX^2,\ HX,\ LX^2,\ LX,\ X^3.
$$
Write $K_i$ for the latter coordinates and put
$$
                      \alpha=2u+3d,\qquad\beta=2v+3e .
$$
Changing only rows 30 downwards gives
$$
 \Delta(K_4,K_5,K_6)=
 (-\Delta Y_{30},-\Delta Y_{29},
        \beta\Delta Y_{30}+\alpha\Delta Y_{29}-\Delta Y_{27}).        \tag{2}
$$
Indeed the exact change of $C$ is $\Delta Y/(P+b(C+C_{\rm new}))$.
The denominator has next slot zero and entries $2(u+d),2(v+e)$
at 22,21. Reduce the changes in degrees six and five by $LX^2,LX$
and keep the resulting cubic. All other changes are old modulo $V$.
In particular the first three $K_i$ and $R$ are constant in (2).

A second finite mark at $\lambda\ne0$ is equivalent to a real
square for the class
$$
       (M+\lambda R/2)^2-(P+\lambda G)
                   =D^2+\lambda K+\lambda^2R^2/4\bmod V .
$$
Denote its six coordinates by $(p,2w,2y,c_1,c_2,c_3)$. They are
$$
 \begin{aligned}
  p &= q^2+K_1\lambda+\lambda^2/4,\\
  w &= qm+K_2\lambda/2+g\lambda^2/4,\qquad
  y = qn+K_3\lambda/2+j\lambda^2/4,\\
  (c_1,c_2,c_3)&= Q(f,m,n)+\lambda(K_4,K_5,K_6)
                                  +\lambda^2 Q(r,g,j)/4,\\
  Q(B,C_1,C_2)&=(2BC_1-UB^2,2BC_2-JB^2,2C_1C_2-hB^2).
 \end{aligned}                                                      \tag{3}
$$
The square conditions are
$$
          A^2=p,\qquad AC_1=w,\quad AC_2=y,\qquad
                      Q(B,C_1,C_2)=(c_1,c_2,c_3).                  \tag{4}
$$
At a genuine infinite position $G$ is a product
$(T+V')R\bmod V$ for some $V'\in V_8$. Equivalently $K$ belongs
to the image of multiplication by $R$ on $V_8$ modulo $V$.
Indeed a constant in the degree-eight operand is immaterial,
and its remaining entries are forced by the cross coordinates.
Thus the coefficient of $\lambda$ in (3) is a tangent vector
to the square at $R/2$ in the infinite-position test.

For necessity on the whole upper block in the parallel histories,
suppose the actual output is $(P+bG'+u')G'+w'$ with
$u',w'\in V$ and monic $G'$ of degree 20. Apply FIFTH-MARK (4)
to this output. It gives the same class $[C]_+\bmod V$ and the
quadratic (1) using only the rows being matched. This applies
also if $G'$ itself is the degree-20 product. Section 4 below
treats the other histories.

## 2. General fifth spaces and arbitrary compatible upper targets

Consider one fixed linear condition on $(K_4,K_5,K_6)$, with
normal vector $l\ne0$. Suppose
$$
          q\ne0,\qquad l\cdot(m-Uf,n-Jf,-hf)\ne0 .                  \tag{5}
$$
Then any real value of this condition can be kept by a real
second mark. In fact for every sufficiently small real
$\lambda\ne0$ choose the analytic square root $A$ with $A(0)=q$,
solve for $C_1,C_2$ in (4), and put $B=f+\lambda z$.
The remaining required vector of $K_i$ is
$$
 \frac{Q(f+\lambda z,C_1,C_2)-Q(f,m,n)-\lambda^2Q(r,g,j)/4}
      {\lambda}.
$$
It is analytic at zero. Its value there is affine in $z$ with
slope $2(m-Uf,n-Jf,-hf)$. Solve the scalar condition first at
zero and then analytically for small $\lambda$ by (5).
The two factors of the new product are obtained by adding and
subtracting $AH+BL+C_1X^2+C_2X$ from $M+\lambda R/2$.

For fixed $Y_{30},Y_{29},Y_{27}$ respectively, with the other
two allowed to vary, (2) gives the three normals
$$
                       (1,0,0),\quad(0,1,0),\quad(\beta,\alpha,1).
$$
The condition (5) for all three of these is a nonempty open
condition on the fifth state alone. For example take a head
with $\alpha=\beta=0,\ U=J=0,\ h=1$, and $q=f=m=n=1$.
For $q\ne0$ and $(m,n)\ne(0,0)$ one recovers $M$ modulo constants from the cross
entries of $P$, then $D$ up to sign modulo constants by its
square, using the last entry to recover $f^2$ and a nonzero middle
entry to recover $f$. Thus the simultaneous condition is well defined on this
general locus of fifth spaces.

After the three entries are set, any rows 26 through 24 may
be prescribed. Take $G=[C]_+$ using those rows. Its class is
available by subtraction of the two marked products, dividing
by $\lambda$ and correcting by $V$. Then $(P+bG)G$ agrees
with $Y$ through 24, since $C-G$ has order at most $-1$.
The same last step applies at a genuine infinite position.

The determinant for the extension through 18 in
[FIFTH-MARK §5](FIFTH-MARK.md) is, by
[CATALAN-TAIL (1)](CATALAN-TAIL.md),
$$
                 h^2(Ur-g)(q^2-K_1^2).                              \tag{6}
$$
Indeed the other root there is $-K_1$ by comparing the first
square coordinate after multiplying $p$ in (3) by four,
and the coefficient at $-2$ of $P/C+2b$ is $Ur-g$ from
the three high rows. Thus this determinant is independent
of all four rows $30,\ldots,27$. When nonzero, any prescribed
rows 26 through 18 work by that linear solve, keeping the very
same marked pencil. The six old readout slots are then arbitrary
as usual.

## 3. A stronger result when changing 29 and 27

Here the fixed equation is the first low entry $c_1$.
For $p>0$ and $U\ne0$ it has a real solution exactly when
$$
                          w^2-Up c_1\ge0 .                           \tag{7}
$$
The other two entries are then freely recovered from (4)
and (2). The constant term of (7) is $q^2(m-Uf)^2$ and its
fourth-degree coefficient is $(g-Ur)^2/16$. If the latter
is nonzero take a large finite position. Otherwise the cubic
coefficient is
$$
                    U\bigl(r(K_2-gK_1)-K_4\bigr)/4 .
$$
If it is nonzero, take a sufficiently large position with
the appropriate sign. If it also vanishes, use an actual
infinite position. To check this, multiplication of
$R$ by $AH+BL+C_1X^2+C_2X$ has first three coordinates
$A,C_1+gA,C_2+jA$ and fourth coordinate
$rC_1+(g-Ur)B$. Thus the precise compatibility at $g=Ur$
is $K_4=r(K_2-gK_1)$ and the two free low entries can again be
recovered. This proves the assertion for **all** $U\ne0$.
Exchanging the roles of $U,J$ and the two middle coordinates
gives the corresponding assertion for changing 30 and 27.

For clarity the exact parallel test at $U=0$ is also simple.
If $w$ is not identically zero, choose a large finite position
where $p>0,\ w\ne0$. Otherwise $g=K_2=0$ and the infinite
position works exactly when $K_4=0$. A finite nonzero position
then works precisely if either $p>0,\ c_1=0$, or $p=0,\ y=0$.
In the last case choose $A=0$ and solve $2BC_1=c_1$ without
other low restrictions. If $p<0$ there is no real square.
Thus the generality qualification in §2 can be replaced by
tests of degree at most two here.


## 4. A guard excluding all serial continuations

For the negative examples we use $r_0\ne0$ in (1). This excludes
every continuation of the fixed fifth space other than the two
parallel cases of §1. Here is a direct verification for the
degree-44 output, including all nongeneric choices of the
remaining two products.

If gate six uses the degree-24 direction nontrivially, its
degree is $48,36,32,28,26,25$ or it adds nothing to the space.
In the degree-48 case any nontrivial further multiplication using
that new direction has degree above 48. A cancellation against
a product of two old operands can remove the degree 48 only
by cancellation of the $P^2$ coefficient, leaving degree at
most 36. At degrees $28,26,25$ the complementary degrees
$16,18,19$ are not available. If gate six uses neither
degree-24 direction in its inputs, it has degree at most 24.
At degree 24 its leading term is $T^2$ after normalization
and its difference from $P$ has degree at most 20. Hence
the last multiplication can reach 44 only with a monic
degree-20 direction, either this difference suitably normalized
or the product of degree 20 itself. This gives exactly the
parallel forms used in §1, absorbing the two higher readouts
by constant shifts.

In the remaining serial cases gate six has degree 32 or 36.
Write it as $(P+u')V_1$ with $u'\in V$, where
$V_1\in V$ has degree 8 or 12. The other final operand
$V_2\in V$ has the complementary degree 12 or 8. Adjust
constants to absorb the readout of the sixth product. The
output then has the form
$$
         ((P+u')V_1+aP+v')V_2+cP+w',
                    \qquad v',w'\in V .
$$
After division by $P$, the terms $V_1V_2+aV_2+c$ lie in
$V^2$. The term $u' V_1 V_2/P$ has degree at most eight
with seventh entry zero, by centering and the old degree
list. All other terms have degree at most zero. Consequently
the residue after further division by $H$ vanishes, which
requires $r_0=0$. This depends only on the block through 31.

## 5. Obstructions for a single change

These tests are polynomial necessities. They do not divide
by $p$ or by a projected difference. In particular they also
test $p=0$, vanishing denominators and exceptional signed choices.

**Only row 29 free.** The retained entries in (3) are $c_1$
and $z=c_3+\alpha c_2$, by (2). Set
$$
 \begin{split}
 h'&=h+\alpha J,\qquad l=h'w-\alpha U y,\\
 N_*&=p(h'c_1-Uz)+2Uwy,\\
 \mathcal F_{29}
    &= 8wy l^2+4\alpha N_* y l-h'N_*^2-4p z l^2 .                  \tag{8}
 \end{split}
$$
This homogeneous quartic in the six coordinates vanishes on
every square. Indeed for $x=AB$ one has
$$
       2xw-Ux^2=p c_1,\qquad
       2wy+2\alpha xy-h'x^2=p z .
$$
Their combination gives $2xl=N_*$. Multiply the second equation
by $4l^2$ and substitute. For **only row 30 free** use
$\mathcal F_{30}$ from (8) by exchanging
$w,y$, $U,J$, $c_1,c_2$ and $\alpha,\beta$.

**Only row 27 free.** Keep $c_1,c_2$ and use
$$
       \mathcal F_{27}
       =4(Jw-Uy)(c_1y-c_2w)-p(Jc_1-Uc_2)^2.                        \tag{9}
$$
It vanishes on every square by (4), since
$c_1y-c_2w=B^2(Jw-Uy)$ and $Jc_1-Uc_2=2B(JC_1-UC_2)$.

Along (3) these obstructions have zero constant term and
zero highest possible term, because both end vectors are
squares. Thus
$$
               F_i(\lambda)=\mathcal F_i/\lambda                  \tag{10}
$$
is a polynomial of degree at most six for $i=29,30$, or four
for $i=27$. A nonzero finite mark requires $F_i(\lambda)=0$.
An actual infinite mark forces the coefficient of the stated
maximal degree to vanish as well. Indeed the coefficient
immediately below the highest possible one in $\mathcal F_i$
is its derivative at the leading square on the vector $K$.
This derivative vanishes on the tangent image described in §1.

It follows that a strictly definite binary form obtained by
homogenizing $F_i$ to this stated degree excludes **every**
parallel continuation when just row $i$ and row 28 may change.
By §4, doing so at every real root of (1) with $r_0\ne0$
excludes all continuations of the fixed fifth space. Strict
definiteness is open by compactness of the unit circle.
There is no bound on the size of a permitted row change
in this argument.

## 6. An exact geometric example at row 29

Use
$$
 \begin{gathered}
 L=X^4,\quad H=X^8+uX^6+vX^5+X^3,\qquad h=1,\quad U=u,\ J=v,\\
 E_0=X^2+\zeta X,\qquad S=H+E_0,\qquad M=T,\qquad
 D=2S+\epsilon E_0,\qquad P=T^2-D^2,\\
       Z=SP,\qquad Y=[\sqrt{Z^3/S}]_+ .
 \end{gathered}                                                      \tag{11}
$$
This $Z$ is a real six-product C continuation of the given
fifth space. The leading logarithmic drops are compatible.
The degree-20 inverse has $r_0=-2,r_1=0$, hence real roots
$b=1,-1$. For both roots its class is
$$
 \begin{split}
      G&\equiv ST-bS^2+\Gamma\pmod V,\\
 \Gamma&=-2\epsilon\{L E_0+(u\zeta+v)X^3\}
        -5b^3\{uLX^2+vLX+(1+2uv)X^3\}.                            \tag{12}
 \end{split}
$$
To check it use $Y=S P^{3/2}$ formally, as its omitted
negative powers do not affect the desired rows. The Catalan
formula through the needed orders begins with
$$
 S\sqrt P-bS^2+2b^2S^3/\sqrt P-5b^3 S^4/P
                   +14b^4 S^5/P^{3/2}.
$$
Subsequent terms have order at most zero. The last explicit
term has degree four with zero cubic. Expand $\sqrt P$ about
$T$. Up to degree at most four with cubic missing, the result
is
$$
 ST-bS^2+(2b^2-2)S^3/T-2\epsilon S^2E_0/T-5b^3 S^4/T^2 .
$$
Indeed all the degree-four errors begin with a centered term.
After division by $H$ only the third summand has a residue,
equal to $2b^2-2$ since $S/H=1+O(X^{-6})$. At either root,
$S^2E_0/T$ and $S^4/T^2$ can be replaced modulo old entries
by $HE_0/L$ and $H^2/L^2$ respectively. Their reductions
are the two braces in (12). In particular the cross term is
$R=S$ and $K_1=b$. The determinant (6) is $-3$ for each root.

First set $u=v=\epsilon=0$. At the specific sample $\zeta=0$
this gives $S=H+X^2$, $D=2S$, and $\Gamma=-5b^3 X^3$.
More generally for any $\zeta$ the trial class is
$$
              p S^2+5 b^3\lambda X^3,\qquad
              p=4+b\lambda+\lambda^2/4>0 .
$$
Hence $w=p,\ y=\zeta p,\ c_1=c_2=0$ and
$c_3=2\zeta p+5b^3\lambda$. The two sextics are
$$
          F_{29}=-20 b^3p^3,\qquad F_{30}=\zeta^2 F_{29}.           \tag{13}
$$
Both signs of $b$ give strict definiteness for $F_{29}$,
including at $\zeta=0$. Thus an entire open neighborhood of
that example excludes matching through row 27 by varying
29 and 28, even though every other upper entry may be
perturbed independently subject to compatibility. For
$\zeta=1$ both single changes of 29 or 30 fail openly.

## 7. All three single changes fail on the same open set

Keep $\zeta=1$ and perturb $u,v,\epsilon$ away from zero,
with $u\ne v$ and $0<\epsilon\le2$. For the row-27 test,
equations (3),(12) give
$$
 \begin{gathered}
 w=y=p+2\epsilon,\qquad
 c_1=\lambda(2\epsilon+5b^3u),\qquad
 c_2=\lambda(2\epsilon+5b^3v),\\
 F_{27}=-4(v-u)^2\{5b^3(p+2\epsilon)^2+\epsilon^2\lambda p\}.
 \end{gathered}                                                      \tag{14}
$$
In this computation $S L$ need not be old.
In fact $SL=T+LX^2+LX$ at $\zeta=1$. All square coordinates
here use $H$ as in (3), so both lower terms are included.

Set $\lambda=4b t$, $P_t=1+t+t^2$, so $p=4P_t$. The expression
inside braces is $16b$ times
$$
 \begin{split}
  5(P_t+\epsilon/2)^2+\epsilon^2 tP_t
    &=(5-\epsilon^2)P_t^2+
        \epsilon^2(t+1)^2P_t+5\epsilon P_t+5\epsilon^2/4>0 .
 \end{split}
$$
The leading term is nonzero, so (14) too is strictly definite.
Choose the perturbation small enough for both strict sextic
tests in (13) to persist, for example along
$u=\epsilon,\ v=2\epsilon$ as $\epsilon$ decreases to zero.
At each sufficiently small positive value the three single
changes therefore all fail, for both roots. Condition (5) holds
for the three normals of §2 at these points: in the $H$ basis
$q=2,f=0,m=n=2+\epsilon$, and $\alpha,\beta$ are both positive.
Thus every pair of changes succeeds on those same data with
arbitrary prescribed rows through 18, by (6).

Finally all these strict conditions persist on an open
neighborhood of each such point in the real compatible data.
The quadratic roots remain separate, $r_0\ne0$ persists, and
the coefficients of (8)–(10) depend continuously on the
state and upper block at either root. This proves the
simultaneous assertion. It also gives an open family within
the degree-32 geometric construction by continuity in its
parameters. No closure of a union over different fifth
states is taken here.

## 8. Arbitrary finite menus of one-dimensional changes

Fix in advance any finite list of nonzero vectors
$(a_{30},a_{29},a_{27})$ in row space. Allow an arbitrary
real multiple of **one** vector from this list, still
allowing an independent arbitrary change of row 28. There
is a common nonempty open set as above on which none of these
choices allows attainment through row 27. In contrast, a
prescribed two-dimensional subspace of changes in row space
suffices for each general fifth state and all compatible real
upper data passing (1), by (5). For any finite list of such
planes one can impose the corresponding generality conditions
simultaneously: (2) is invertible, and given the prefix the
slope vector of (5) ranges over all three coordinates as
$m,n,f$ vary since $h\ne0$.

For the negative statement, by (2) each row direction becomes
the following direction on the low triple:
$$
          (v_1,v_2,v_3)=(-a_{30},-a_{29},
                     \beta a_{30}+\alpha a_{29}-a_{27}).            \tag{15}
$$
If $(v_1,v_2)\ne0$, choose a nonzero two-vector $l$ orthogonal
to this pair and take
$z_0=-v_3(v_1,v_2)/(v_1^2+v_2^2)$. The two retained expressions
are
$$
     c_l=l\cdot(c_1,c_2),\qquad z=c_3+z_0\cdot(c_1,c_2).
$$
In particular $z_0$ varies with the prefix and includes the
cubic effects of both upper rows. Write $w_l=l\cdot(w,y)$,
$w_0=z_0\cdot(w,y)$, $U_l=l\cdot(U,J)$, $h_0=h+z_0\cdot(U,J)$.
The required homogeneous quartic is
$$
 \begin{split}
  L_*&=h_0 w_l-U_l w_0,\qquad
  N_*=p(h_0 c_l-U_l z)+2U_lwy,\\
  \mathcal F&=8wy L_*^2+4N_*w_0 L_*-h_0N_*^2-4p z L_*^2.          \tag{16}
 \end{split}
$$
Indeed the two equations on $x=AB$ become
$2xw_l-U_l x^2=pc_l$ and
$2wy+2xw_0-h_0 x^2=p z$, so the same elimination as in (8)
applies, including the tangent test at infinity.

Take (11) at $u=v=\epsilon=0$. Choose a nonzero $\zeta$
such that $l_1+\zeta l_2\ne0$ for every direction above.
This is possible after excluding at most finitely many values.
Both roots of (1) then give
$$
             \mathcal F/\lambda
                    =-20 b^3 (l_1+\zeta l_2)^2p^3
$$
for each of the directions. All these forms remain strictly
definite on a common neighborhood by finiteness.

If the first two entries of (15) are both zero, the direction
is pure row 27. For the preceding choice of $\zeta$ take
$0<\epsilon\le2$ and $v\ne\zeta u$ while keeping all changes
small enough. Now
$$
 (w,y)=(p+2\epsilon)(1,\zeta),\quad
 (c_1,c_2)=\lambda\{2\epsilon(1,\zeta)+5b^3(u,v)\}.
$$
Thus (14) holds with $(v-u)^2$ replaced by $(v-\zeta u)^2$.
The strict sign proof in §7 is unchanged. This covers the
pure direction without any lower bound on the initial size
of its perturbation. The coordinate axes may always be
included in the finite list. Choosing $(u,v)$ also off
$v=-\zeta u$ preserves all three conditions (5) in the
coordinate directions. Strictness again proves openness.

## 9. Exact arithmetic checks

Run [single_29.py](single_29.py) with Python, SymPy and
assertions enabled. See the [local replay](single-29-replay.txt).
The script keeps $u,v,\epsilon,\zeta$ symbolic, constructs the
geometric upper series by the square-root recursion, then
uses ordinary triangular division for $C(P+bC)=Y$ with
independent symbolic changes of rows 29 and 28. It verifies
(12), the two homogeneous identities on a free square, both
sextics in (13), and the factorization and positive identity
of (14) with general $\zeta$. It also checks (16) and its
definite base value. All operations are exact. The open neighborhoods
and history exclusions use the proofs in the text.
