# A pair of quotients recovers the joint local parameters

Use [the joint fibers](JOINT-FIBERS.md) and the ordered charts
of [CUBIC-LINE](CUBIC-LINE.md). In either
construction let $z$ be the 43 actual seven-product parameters of
the base polynomial $Y_0$. In the second construction take the
quotient by the effective last operand of the eight-product program.
Vary $z$ near the corresponding point. The parameters of the
problem are $z$ and $\alpha$, hence **44** in total, or **43**
when $\alpha$ stays fixed. In particular $Y_0$ is allowed to move.

Write $E=\langle 1,X,X^2,X^4\rangle$, and let $Y_*$ denote the
shifted polynomial. Put
$$
 Y_*=Y_0+\alpha A+\beta B+cT+dH,\qquad
 Q_{i0}=[Y_0/D_i]_+,\qquad Q_{i*}=[Y_*/D_i]_+
$$
for $i=A,B,C$, using the polynomial quotient at infinity.
Here $A,B,T,H$ on the right of the first equation come from $z$,
whereas $D_i$ is the monic degree-12 operand of extension $i$.
The 126 extension parameters and $\beta,c,d$ are determined
locally by the 129 equations. Use the solution branch through each
of the two certified configurations.

**Result.** Any single $Q_{i0}$ or $Q_{i*}$ is a submersion to
the 31-dimensional centered monic degree-32 space, also with
$\alpha$ fixed. For every $i$, the pair $(Q_{i0},Q_{i*})$ has rank
**39**, or **38** with $\alpha$ fixed. These are also the ranks of
the joint map to all six quotients. All these statements persist in
neighborhoods of the two points.

In fact, after the five unchanged directions described below are
removed, local coordinates are all 31 variable coefficients of
$Q_{i0}$, rows 4 through 10 of $Q_{i*}$, and $\alpha$ when it
varies. Thus any one pair determines the other two pairs locally
on these branches. There is no assertion of global injectivity.

## The five directions and the extra coefficient

In the seven-product chart vary only $z_{38},\ldots,z_{42}$.
They are the final readout on $H,X^4,X^2,X,1$. Adding any element
of E to $Y_0$ adds the same element to $Y_*$ by changing only
the E readouts of the three extensions. Adding $sH$ to $Y_0$
is canceled by changing $d$ to $d-s$ so $Y_*$ does not change.
These are exact solutions of the extension equations. Their local
uniqueness keeps every $D_i$ unchanged. All six quotients are
unchanged since the input changes have degree below 12. This gives
a common kernel of dimension at least five in both domains.

At fixed $\alpha$, take input columns $z_0,\ldots,z_{37}$.
The 38 rows stated above give a nonsingular minor in each case.
This supplies rank 38 and proves that exactly the five listed
directions form the common kernel. Allowing $\alpha$ to vary adds
one independent row by the exact identity
$$
                   [X^{12}]\,(Q_{i*}-Q_{i0})=\alpha .
$$
It holds since the degree-24 coefficient of $Y_*-Y_0$ is $\alpha$
and the common divisor is monic of degree 12. The inverse function
theorem on the selected coordinates proves the local recovery.
The 31 base rows are already independent in each minor. A Gram
matrix check gives rank 31 on the 31 shifted rows separately.

## Computing the minors

Let $M$ denote the derivative of the 129 equations in the 129
dependent variables, with the extension outputs minus $Y_*$. The
derivative on the first 38 inputs is computed by solving the linear
system with matrix $M$. The right side repeats three times the
43-by-38 derivative of $Y_*$ with $\alpha,\beta,c,d$ held fixed.
In particular the changes of the four polynomials $A,B,T,H$ must
be included. Use the resulting rows of the solution to differentiate
each $D_i$ and its extension output, the latter giving the full
change of $Y_*$. For either quotient $Q=[Y/D]_+$ use
$$
                     \dot Q=[(\dot Y-Q\dot D)/D]_+ .
$$
Indeed the derivative of the remainder has degree below 12.

[Independent verifier](joint_arb.py), [replay](joint-arb-replay.txt).
Run Python 3.10 or later with python-flint, with assertions enabled.
The default data directory is next to the script. An optional first
argument supplies a different directory. Only the two integer seed
lists and joint_fibers.json are read. The verifier uses 800-bit Arb
balls and reverse differentiation in the polynomial ring. At a
product gate the incoming adjoint is multiplied by the opposite
operand for each input. The adjoints of the scalar leaves are the
full derivative polynomials.

The code re-certifies the two base points, the joint roots and
the alternative six-product inverses. For a center $x$, a midpoint
preconditioner $C$ and radius $r$, it requires
$$
 \|C f(x)\|_\infty<2^{-20}r,\qquad
 \|I-C Df(x+[-r,r]^m)\|_\infty<2^{-20}.
$$
These are contraction tests, with all earlier root boxes retained.
The radii at the three stages are $2^{-520},2^{-310},2^{-150}$.
The point proposals alone are not used for conclusions. Square
regularity checks on the boxes require defect less than $2^{-60}$.
The six selected 38-by-38 determinants all have absolute value
greater than $2^{-20}$. These are determinants of actual implicit
derivatives, including the moving divisors. The 129-by-129 solve
uses interval linear algebra after midpoint preconditioning.

For clarity the quotient correction in the eight-product case
uses both high readout terms. Write the last output as
$(Z+P)D+W+\gamma Z$, where $W$ omits the $Z$ column and $\gamma=z_{53}$
in the eight-product coordinates. The effective operand is $D+\gamma$,
so the quotient is exactly
$$
                 Z+P+[(W-\gamma P)/(D+\gamma)]_+ .
$$
The correction belongs to the seven-product old space by the same
quotient identity as in the three extensions. To see that identity
directly, take $D=T+J$ with $J$ in $E+\langle H\rangle$. Among
products of the old registers only $T^2,TH,H^2$ and the products
of $T$ with $E$ can give nontrivial high quotients. Use
$T^2=(T-J)D+J^2$ and $TH=HD-HJ$. Quotients of $J^2,HJ,H^2$
have degree at most four and no cubic term. The other products give
quotients of degree at most two or a member of E. Thus division
takes the span of old products into the old space. The zero-overlap
tests in polynomial reassembly are consistency checks on these
algebraic identities, separate from the contraction proofs.
