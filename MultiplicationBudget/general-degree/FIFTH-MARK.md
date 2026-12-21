# A five-product state determines the possible real continuations at 44

Use the real same-degree model, with all polynomials monic and centered
at their specified leading degrees. A direction supplied by one actual
product will be called a mark, as in [the marked curve](MARKED-CURVE.md).
The data shared with degree 32 are the **first five** spaces, including
one marked degree-24 direction. No connection between unrelated targets
is assumed.

**Results.** Given these data and a degree-44 target $Y$ with compatible
leading rows, one quadratic using only degrees 44 through 31 gives at
most two possibilities for the sixth space. Its nonnegative discriminant
is necessary and sufficient for matching that entire block by genuine
real products. With the next four rows included, each candidate space is
specified fully. A real second mark must still exist.

At **every successful inverse of a general target**, either choice of
which product is first gives the following stronger result.

* The first five spaces and the target through degree 27 determine the
  sixth space uniquely. The other quadratic root fails even over the
  complex numbers. There is also a separate exclusion of that root by
  the final product equation, ignoring the second mark.
* The next nine entries, at $26,\ldots,18$, may be prescribed
  arbitrarily. One six-by-six **linear** solve recovers the final two
  factors. After specifying the six final readout entries the other
  twelve entries are a quadratic polynomial graph. Its exact equations
  are below. It is a closed graph at fixed regular data, without any
  boundedness convention on the parameters.

These assertions apply separately to all first marks, with no global
choice of a branch. They do not assert existence of a successful state.
See §6 for the full-image quantifiers and
[the singular calculation](CATALAN-TAIL.md) for rank losses.

## 1. The shared state

Use
$$
 \begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad V_8=E+\langle H\rangle,\quad
 V=V_8+\langle T\rangle,\quad T=HL,\quad L=X^4+dX^2+eX,\\
 H=X^8+u_6 X^6+u_5 X^5+u_4 X^4+u_3 X^3+u_2 X^2+u_1 X,\qquad
 h=\operatorname{res}(H/L)\ne0 .
 \end{gathered}
$$
Here $\operatorname{res}$ takes the coefficient at $-1$ at infinity,
and $[\,]_+$ takes polynomial part. A series written as $O(X^a)$
has degree at most $a$, also for negative integers $a$.
The actual fifth space is $S=V+\langle P\rangle$ with
$P=(T+U_1)(T+U_2)$ modulo $V$, $U_i\in V_8$. Choose any monic
representative for $P$. We assume the factors are real. Use the three
logarithmic drops $2,3,5$ of [head recovery](HEAD-RECOVERY.md),
denoted by brackets without a plus. For a genuine degree-44 extension
$$
 [P]=2[T],\qquad [Y]=4[H]+3[L].
$$
The three entries of $Y$ are tested first. They follow from the
leading terms and the absence of the next slot in the corrections
starting at drop four.

For comparison, a six-product C continuation of this state at degree
32 has the simple exact test
$$
 D=[Z/P]_+\in H+E,\qquad Z-PD\in V+DV.                           \tag{1}
$$
Indeed its form is $(P+u)D+w$ with $u,w\in V$. The correction
$uD+w$ has degree at most 20, strictly below 24, so division recovers
$D$ exactly. Conversely this decomposition is a real program.

In the sole dominant seven-product history choose one of the two
degree-24 products first. The final form is
$$
 Y=(P+bG+u)G+w,\qquad u,w\in V,\qquad \deg G=20 .                 \tag{2}
$$
Here $G$ is monic and $W=V+\langle P,G\rangle$ must contain a
second genuine degree-24 mark, i.e. $P+\lambda G$ modulo $V$ with
$\lambda\ne0$. This normalization follows by absorbing the two
higher readouts into constants of the two factors, as in
[the pencil test](PENCIL-44.md). It permits arbitrary representatives
of $G$ modulo $V$. Given such a mark one obtains $G$ by subtraction
and scaling.

## 2. A nonlinear quotient with just two candidates

Take the unique degree-20 Laurent solution of
$$
 C(P+bC)=Y,\qquad
 C=\sum_{\ell\ge0}(-b)^\ell\frac1{\ell+1}\binom{2\ell}{\ell}
              \frac{Y^{\ell+1}}{P^{2\ell+1}},\qquad
 R=\frac{C}{P+2bC}.                                               \tag{3}
$$
The Catalan recurrence verifies the solution by multiplication, and
the leading terms force uniqueness by subtraction. This includes
$b=0$. Successive terms start at degrees $20-4\ell$. The three
drops give $[C]=2[H]+[L]$ and
$$
 J=1/R=L+c+O(X^{-2}),\qquad c\in\mathbb R .
$$
Indeed $P/C$ is centered with the three drops of $L$, and adding
$2b$ changes just its constant part.

Set $D=C-G$ for an actual solution of (2). Then
$$
 D(P+b(C+G))=uG+w,\qquad
 D=uR+\frac{-uD+bD^2+w}{P+2bC}.                                  \tag{4}
$$
The first identity gives $\deg D\le8$ and the second gives
$[D]_+=[uR]_+\in V_8$. Here $[TR]_+\in H+E$,
$[HR]_+\in E$, $[LR]_+=1$. Hence necessarily
$$
                     W=V+\langle P,[C]_+\rangle.                   \tag{5}
$$
This uses $Y$ only through degree 27. Any change of degree at most
26 changes $[C]_+$ by an element of $\Pi_2\subset V$.

Now $[C]_+\in V^2$ is equivalent to $\operatorname{res}(C/H)=0$,
where $V^2$ denotes the span of products. Indeed subtract
$H^2(L+\gamma)$ using row 16 and the three fixed drops to leave
degree at most 14. Its remainder modulo $H$ has degree at most six
exactly under the residue condition. Use the direct decomposition
$V^2=\Pi_6+H\Pi_6+H^2\langle1,L,L^2\rangle$ from
[PENCIL-44 §1](PENCIL-44.md#1-a-basis-and-its-product-space).
Thus the only candidates for $b$ are the real roots of
$$
 f(b)=r_0-r_1 b+2h b^2=0,\quad
 r_0=\operatorname{res}\frac{Y}{HP},\quad
 r_1=\operatorname{res}\frac{Y^2}{HP^3}.                           \tag{6}
$$
The $\ell=2$ term uses $\operatorname{res}(Y^3/(HP^5))=h$
since this is a degree-four series with the drops of $H/L$.
The term at $\ell=3$ has degree zero and missing next entry.
All higher terms have degree at most $-4$ after dividing by $H$.

**Sharp block test.** After matching the three logarithmic drops,
the leading block $44,\ldots,31$ is attainable over the stated
five-product prefix exactly when
$$
                             r_1^2-8h r_0\ge0 .                    \tag{7}
$$
Necessity follows from (6), whose data use just this block. For
sufficiency take any real root and use (5). Write
$P+\lambda[C]_+=T^2+T A_\lambda+M_\lambda$ modulo $V$, with the
four and six coordinates of [PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil).
The first square coordinate of $A_\lambda^2-4M_\lambda$ is monic
quadratic in $\lambda$, so choose $\lambda$ large enough to make
it positive. The first three square coordinates are
$(a^2,2ac,2ad')$ and can now all be matched by real numbers.
The other three coordinate vectors $LX^2,LX,X^3$ have degree at
most six. The resulting real product therefore provides a monic
$G'$ equal to $[C]_+$ up to degree-six changes, after correcting by
$V$ and dividing by $\lambda$. Then $(P+bG')G'$ is correct through
degree 31 by (3). This also works at equality in (7). At fixed
higher rows the slope of $r_0$ in $Y_{31}$ is one and $r_1$ is
unchanged, so (7) is a genuine half-line restriction for this $S$.

## 3. The second mark and seven linear residue equations

For each real root $b$ test whether (5) has a second real mark.
Use the two quintics of PENCIL-44 for $P+\lambda[C]_+$.
The known first mark is at zero. On the ordinary open set their
monic gcd is $\lambda(\lambda-\lambda_*)$, and the real square
test at $\lambda_*$ is essential. Outside those guards the original
square equation or [the direct test](CATALAN-TAIL.md) applies.
Knowing the root $b$ or its discriminant is insufficient.

Write $x$ for the $T$ coefficient in $u$ and put $u'=u-x^2$.
**Seven necessary conditions are linear in $u'$**:
$$
                [X^{-i}]C=[X^{-i}]\,(u'R),\qquad 1\le i\le7.          \tag{8}
$$
Indeed (4) gives $D=xH+O(X^4)$ and
$(-uD+bD^2+w)/(P+2bC)=-x^2/L+O(X^{-8})=-x^2 R+O(X^{-8})$.
This proves (8). Conversely form the matrix
$$
 M_{i,q}=[X^{-i}]\,(Rq),\qquad i=1,\ldots,6,\quad q=T,H,L,X^2,X,1 .
$$
If it is invertible solve the first six rows of (8), and put
$$
 G=[C-u'R]_+,\qquad F=P+bG+u'+x^2 .                              \tag{9}
$$
Then $\deg(Y-FG)\le17$, with coefficient at 17 equal to the
left side minus the right side of row seven of (8).
To see this, $D=C-G=u'R+O(X^{-7})$ with $D=xH+O(X^4)$.
In the identity
$$
 Y-FG=(P+2bC)(D-u'R)-x^2 C+(u'+x^2)D-bD^2
$$
the last three terms together have degree at most 16 because
$C=TH+O(X^{16})$. The $17$ slot comes from the first term.
Finally require $Y-FG\in V$. This is exact, including all low
rows. Once the mark test holds, (9) and this last linear
membership give an actual seven-product program.

## 4. Two independent ways to exclude the other root

For a general successful inverse the two roots of (6) are distinct.
The given first mark and target through degree **27** already
exclude one root by the second-mark test. Independently, with the
target through degree **17**, the last row of (8) excludes that
same root without a second-mark test. Each statement here concerns
an actual full solution on one side of the comparison.

Here are exact checks at the same point. Use example 1 of
[the pencil script](pencil_44.py) and reduce its first product at
the pivots of $V$ to define $P$. One has
$(h,r_0,r_1)=(-4,36,12)$. Write $g$ for the monic gcd of the
two mark quintics with variable $\lambda$, and $e_7$ for row
seven of (8) after the first six solves.

| $b$ | $g$ | $\det M$ | $e_7$ |
|---:|---|---:|---:|
| $-3$ | $\lambda(\lambda-6)$ | $-848/3$ | $0$ |
| $3/2$ | $\lambda$ | $-3710/3$ | $-74116428277/534240$ |

At the first root both marks split over the reals and (9) returns the
two actual factors. At the other root there cannot be a second finite
position even with complex inputs. Both necessary quintics follow by
substitution of the square coordinates without division.

For genericity, use the irreducible ordered 43-dimensional parameter
chart of [PENCIL-44 §4](PENCIL-44.md#4-why-the-divisions-suffice).
Take the first mark as $P$ modulo old readouts. The actual $b$ is
known on this chart. The other root is rational there by the sum of
roots. Distinctness, the two nonzero determinants, the nonzero
residual at the other root and the indicated degrees and gcd tests
are open algebraic conditions there. For the other root the two
quintics have the known factor $\lambda$ and the remaining two
quartics have nonzero resultant at the witness. For the true root
the two prescribed marks already divide both quintics, and the
remaining factors are coprime at the witness. The discarded
parameter sets have dimension at most 42 and so do the closures of
their target images. Repeat with the two marks exchanged, or use
the exchange automorphism. This proves both assertions simultaneously
at every genuine inverse outside a proper target exclusion.

## 5. A quadratic graph with nine free rows

Fix the first five products and $Y_{42},\ldots,Y_{27}$. Take any
solution of (6) passing the real second-mark test with $\det M\ne0$.
All these tests depend only on the fixed data. Indeed $R$ is given by
$$
 R=\sum_{\ell\ge0}(-b)^\ell\binom{2\ell+1}{\ell}
                         \frac{Y^{\ell+1}}{P^{2\ell+2}} .
$$
One may obtain the formula by the quadratic equation or the binomial
expansion of $(1+4bY/P^2)^{-1/2}$. Terms of $R$ start at $-4-4\ell$.
Changing $Y$ in degree at most 26 changes $R$ only from exponent
$-22$ down, below the $-18$ needed in $M$.

The following are **free**:
$$
      Y_{26},\ldots,Y_{18},\qquad Y_{12},Y_8,Y_4,Y_2,Y_1,Y_0.
$$
Return (9) using the nine entries. Read out the six slots in the given
order using $V$. Exactly the following rows remain:
$$
             17,16,15,14,13,11,10,9,7,6,5,3 .                       \tag{10}
$$
Their values are quadratic or lower in the nine entries, with
additional linear dependence on the six specified readout slots.

Indeed in $C$ any quadratic effect of a perturbation of degree at most
26 has degree at most $2\cdot26-3\cdot24=-20$. Thus both $[C]_+$
and the right data for (8) are affine in the nine entries. Neither
uses any rows lower than 18 for the first six solves. Consequently
$u'$ and $G$ are affine in them, and all changes of $G$ are in $V$.
The only potentially cubic term of $FG$ comes from $x^2G$, whose
cubic part is in $V$. Final readout removes it exactly. This proves
the graph claim. Conversely setting (10) to these computed entries
always gives a genuine program, since the new $G$ is in the original
class (5), the first six equations give the match through degree 18,
and the final readouts match all remaining slots.

In particular the graph is defined for **all** real values of the
fifteen coordinates, even very large ones. At fixed regular data
there is no need to add further points in these coordinates on taking
closure. An unbounded or degenerating family of *different* data
is a separate issue.

## 6. Application to the full open-gap test

For a centered degree-44 target fix the 31 coefficients outside (10).
Allow **all** choices of $L,H,P$ with genuine products, satisfying
the leading conditions and (6), the real mark test and the nonzero
determinant. Form the union of the twelve-vectors delivered in §5.
This is a family over the specified 31 entries. The following
criterion is for the whole budget.

*There is a nonempty full open gap at 44 if and only if, on a
nonempty open set of bases, the twelve-vector union misses an
open subset of the fiber even after taking its fiberwise closure.*

For the forward implication take a product box in an actual gap.
For the converse the union is semialgebraic. The complement in the
total space would have dimension 43 by the semialgebraic fiber
dimension theorem. Equivalently, if it had empty interior it would
lie on a nonzero polynomial equation. On an open set of bases that
polynomial cannot vanish on a fiberwise open patch at each base,
as is seen by comparing its coefficients in the last twelve
variables. Thus an ambient open box is missed. By §4 and
[the seven-product classification](SEVEN-FLAG.md) the closure of the
omitted exceptional histories and inverse data has empty interior.
Removing it leaves an actual open gap, after possibly shrinking the
box. Translation and leading normalization restore the full spaces.
This does not swap closure with a slice at an arbitrarily chosen base.

In regular charts the five-product state has sixteen parameters
(eight on the prefix and eight on the two factors of $P$). The
three leading equations remove three, and the second mark imposes
one more equation at fixed upper block. More precisely, normalize
the first mark and take two ordered products over $V$ and the
scalar $b$. Their 25 parameters determine (5) and the coefficient
of $G$ in the degree-24 factor. One may also vary the three
readouts of $G$ on $T,H,X^4$ to give the upper block. Indeed
the effect of $u$ on $G$ in (4) can be absorbed into these
coordinates modulo $\Pi_2$, and any change of $G$ by those three
readouts is allowed. Conversely the two products and $b$ together
with that block determine the three readouts in $[C]_+$ modulo
$\Pi_2$ by monic reduction. At general points the second position
and its inputs are recovered up to finite choices by §4. The
upper-block projection is dominant by the full-rank seven-product
witness. Thus the 28 parameters over 16 upper entries give
dimension 12 for the general family of states. This explains the
match to (10) but is no real surjectivity theorem. The same space
$S$ can be used in (1), but an arbitrary degree-32 target need
not have an inverse with that $S$. No conclusion here propagates
nonemptiness of the actual gaps.

## Arithmetic and additional tests

[The rational verification](catalan_mark.py) uses only SymPy and
the existing pencil routines. It checks the formal identities,
both eliminations, the actual inverse and a non-affine quadratic
variation of all nine free rows. [Local replay](catalan-mark-replay.txt).
The general graph statement follows by the degree argument above.
[The companion calculation](CATALAN-TAIL.md) treats the singular
linear systems and relates their determinants to the two scalar roots.
All arguments are classical.
