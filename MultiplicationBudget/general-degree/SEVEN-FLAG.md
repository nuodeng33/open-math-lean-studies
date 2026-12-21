# Seven products as a test of a uniform real lifting method

Use the [real same-degree problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
The [regular monomial certificate at degree 42](SEVEN-42.md) and
the sieve here imply
$$
                     d_{\mathbb R}(7)\in\{42,44\}.
$$
At 44 there is exactly one history which can be dominant. Its real
images contain a nonempty open set by [KHAN-BORDER](KHAN-BORDER.md).
This history illustrates a limitation of the method that succeeds at
42. A bounded lift of a generic weighted ray to the monomial is impossible
at 44. The argument and its implication for the general method are in
[WEIGHTED-LIFTS](WEIGHTED-LIFTS.md).

## 1. The short sieve

Put $V_k=\langle1,X,B_1,\ldots,B_k\rangle$ after $k$ actual products.
Only irredundant programs need be considered for independent outputs
of degree at least 43, since six gates admit at most $6^2+2$ normalized
scalars. This uses the independent-output and recorded-basis method
of [Khan](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/mf25.pdf),
as in [KHAN-SIEVE](KHAN-SIEVE.md). The following short calculation
does not need the growth or last-gate refinements of that proof.

Write $D$ for the old pivots, including zero. At the next gate let
$a\ge b>0$ be input degrees and $z$ the new pivot. Both $a,b$ are
in $D$. If $a+b\notin D$ then $z=a+b$; otherwise allow every
missing $0<z<a+b$. The script uses two further necessary tests:

* If an earlier gate with the same input degrees already added $a+b$,
  make its factors and the new factors monic. The difference of the
  two products has degree at most $\max(a+b',b+a')$, where $a',b'$
  are the largest old pivots strictly below $a,b$. The new pivot cannot
  exceed this bound.
* In that case if $a=b$ and the second largest old pivot is $a$,
  write the two products as $(A+U)(A+V)$ and $(A+L)(A+M)$ with $A$
  the same monic representative of degree $a$. The other vectors have
  degrees at most $a'$. After the unique top cancellation the difference
  is $A(L+M-U-V)+LM-UV$. Thus if $z>\max(a,2a')$ then $z-a\in D$.

In a recorded monic basis, the next span costs at most $2k-\ell$ more
scalars. Here $\ell$ can be taken to be the maximum of the following bounds.
Write $h(a)=\#\{d\in D:d>a\}$. Set
$$
 C(a,b,z)=\#\{d\in D:0<d<b,\ a+d>z,\ a+d\notin D\}.
$$

1. $h(a)+h(b)+\max(C(a,b,z),C(b,a,z))$. Normalize each input with no
   constant coordinate. Record one factor and all except the specified
   coordinates of the other factor. Elimination in decreasing degrees
   above $z$ forces those coordinates one at a time, as in KHAN-SIEVE §1.
2. $2k-z+\#\{d\in D:d<z\}$. One can record just a monic new vector
   with old pivot coefficients zero.
3. For a third gate adding degree eight, use at least one unit of loss.
   The coefficient of degree seven of its monic product is already fixed
   by twice the cubic coefficient of the old monic quartic.
4. For $D=\{0,1,2,4,8,16\}$, $a=b=8$, $z=12$, use at least three.
   To verify this let $Q$ be the monic quartic, $W=\langle1,X,X^2,Q\rangle$
   and $A$ a monic degree-eight representative. Then
   $A\in W^2\subseteq P_4+\langle XQ,X^2Q,Q^2\rangle$,
   where $P_j$ denotes all polynomials of degree at most $j$.
   The difference of the monic degree-sixteen products belongs to
   $AW+W^2$. Its dimension is at most $4+8-1=11$ because the intersection
   contains $A$. This space contains $V_3=W+\langle A\rangle$ of
   dimension five. The direction of the difference modulo $V_3$ thus
   needs at most five scalars, saving three of the eight available.

Take the maximum at a gate, without adding savings obtained by different
ways of recording the same span. In the final space $D_{\rm end}$ each
readout coordinate above $r$ is forced to vanish in the pivot basis.
The necessary conditions are therefore
$$
       r\in D_{\rm end},\qquad
       \sum\ell+\#\{d\in D_{\rm end}:d>r\}\le 50-r .
$$
All increments are nonnegative, so a cumulative loss above seven excludes
every degree under consideration.

[seven_paths.py](seven_paths.py) uses just these tests from $D=\{0,1\}$.
The [replay](seven-replay.txt) has 475 surviving histories before the final
readout test and exactly one afterwards. It gives $r=44$ with total loss
six and triples $(a,b,z)$
$$
  (1,1,2),(2,2,4),(4,4,8),(8,4,12),
           (12,12,24),(12,12,20),(24,20,44).                          \tag{1}
$$
In particular, degree 43 is not dense. This does not preclude individual
outputs of degree 43.

For the generic statement, each discarded history has an algebraic
obstruction of its own. The recording argument works over any field of
characteristic zero. Existence of an independent output in the absence
of a relation follows by the minimal-prime proof in ROBUST-GROWTH §1,
imposing the given history by polynomial equalities and nonvanishings
of coefficients and minors. Equivalently the field of the recorded
scalars has transcendence degree at most the number used. The product
of the exceptional polynomials over the finite list of histories is
nonzero. Off its zero set every seven-gate realization of a degree-44
target necessarily has history (1).

## 2. A finite collection of normalized choices at a generic target

Write
$$
 Q=X^4+tX^3,\qquad
 R=X^8+2tX^7+aX^6+bX^5+cX^3,\qquad T=\langle X,X^2,Q,R\rangle .
$$
These polynomials and the constant 1 span $V_3$ in (1).
Conversely they use at most three real products. After $X^2$ and
$Q=X^2(X^2+tX)$, reduce
$(Q+uX^2+vX)(Q+wX^2+zX)$ by the old span.
The three displayed free coefficients of $R$ are
$$
 a=t^2+u+w,\qquad b=t(u+w)+v+z,\qquad
 c=uz+wv-t(uw+t(v+z)).
$$
Choose distinct $u,w$ of the required sum, then solve linearly for $v,z$.

The fourth gate and its new span are
$$
 H=(R+U)(Q+V),\quad U\in\langle X,X^2,Q\rangle,\quad
 V\in\langle X,X^2\rangle,\qquad W=\langle1,T,H\rangle .
$$
For the next two products choose $U_j,V_j\in T$ and form
$$
 B_j'=(H+U_j)(H+V_j)\quad(j=1,2),\qquad D'=B_2'-B_1'.
$$
Write $\lambda=[X^{20}]D'\ne0$. Every output with history (1) has the form
$$
          y=\alpha (B_1'+\rho D'+G)(D'+J)+L,\qquad
             G,J,L\in W,\quad \alpha\ne0.                            \tag{2}
$$
Indeed at each step removing constants and rescaling inputs changes the
product only by an old vector and a nonzero scalar factor. The sixth
gate cannot use the fifth product in either degree-twelve input. At the
last gate a degree-twenty input is a multiple of $D'$ modulo $W$.
Any leftover readout coefficients on $B_1',D'$ are absorbed by changing
the constants of $J,G$ and adjusting $L$. This also shows directly
that (2) uses seven products. For an arbitrary realization, the
normalized fifth and sixth factors record the actual input lines
after removing constant terms.

There are $4+5+16+2+18=45$ scalar coordinates for (2), the same as
the number of target coefficients. The formula is polynomial and is
dominant by the degree-44 certificate in KHAN-BORDER. Thus each normalized
coordinate and every nonzero rational function of the coordinates is
algebraic over the target function field. Outside the zero set of one
nonzero polynomial in the target, all these coordinates and any fixed
finite list of such functions (for example $1/\lambda$ and $1/\alpha$)
are locally uniformly bounded on all preimages. Indeed, clear the
denominators in individual algebraic equations and avoid the vanishing
of their leading coefficients. The usual univariate root bound then
applies on a compact neighborhood. This proves the finite-fiber statement
needed in [WEIGHTED-LIFTS](WEIGHTED-LIFTS.md).

All these constraints concern a common open set. In particular, one may
test real density at degree 44 using (2) alone. The other histories lie in
a closed proper algebraic subset and cannot fill any open hole left by (2).
