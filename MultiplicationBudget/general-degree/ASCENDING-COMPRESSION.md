# Recovering the two leading rows and all symmetries of a possible gap

Let $H$ be a nonempty open gap for degree 32, taken to
be the whole complement of the closed six-product cone in the
exact-degree locus. Write $B$ for the relative closure of its
monic slice. We use the binomial coordinates and operators of
[GAP-RIGIDITY](GAP-RIGIDITY.md). All inverse conditions below are about actual
finite regular programs, before passing to $B$.

The additional geometric input of this note, beyond the ordinary
axes, is a list of **seven even targets**. For each triple
$$
     (h,p,L)=(4,6,2),(6,8,2),(6,8,3),(6,10,2),
                          (8,10,2),(8,12,2),(10,12,2)
$$
$B$ omits the target with $x_0=1$, all other entries
zero except for
$$
 x_{\ell h}=\frac1{\ell!}\prod_{i=1}^{\ell}
                 \frac{\binom{ip}{(i-1)h}}{\binom{ip}{ih}},
                 \qquad 1\le\ell\le L.                           \tag{1}
$$
In ordinary coordinates multiply by $\binom{32}{\ell h}$.
It suffices to have a regular inverse at any nonzero real dilation
of each. The seven needed inclusions in the regular real image are verified
in §6 using four existing seeds.

**Theorem.** Suppose a real linear operator
$A:\Pi_{32}\to\Pi_{32}$ sends $H$ into itself. Suppose the
leading two rows are linearly independent and $A(\Pi_4)$
is not contained in $\Pi_2$. These hypotheses hold if
$\operatorname{rank}A=33$. An output affine change and
nonzero scalar normalize the leading two rows to $x_0,x_1$.
Through row 29 all rows of the normalized operator are triangular,
meaning row $j$ uses only columns $k\le j$. Its first four
rows have the form (1) of [GAP-RIGIDITY](GAP-RIGIDITY.md), allowing a constant
second drop. By that theorem, on every polynomial $Y$ the normalized operator
is therefore $Y\mapsto Y+c\partial_X^{28}Y$ modulo $\Pi_2$.
The entire argument permits a different real program and different
limiting parameters for every coefficient vector.

The same conclusion holds at any rank if the leading two rows are
already normalized, regardless of whether the low readouts survive.

## 1. Normalization by the quartic readout

The only input on missing fibers here is the tail assertion of
[PLANE-GAPS](PLANE-GAPS.md). In some nonempty open set of centered monic gap
directions $y$, each $y+sX^4$ stays in the gap on both
sufficiently distant tails. The threshold may depend on $y$.
Translation by $b$ keeps that same threshold for
$T_b y+s(X+b)^4$.

Write $\lambda$ for the leading functional of $A$.
It must vanish on $\Pi_4$. Otherwise let $j\le4$ be the least
degree with $\lambda(X^j)\ne0$. The ratio
$-\lambda(T_b y)/\lambda((X+b)^4)$ has magnitude asymptotic
to a nonzero constant times $|b|^{28}$. For large $b$ this
choice of $s$ puts an input in the gap and its output on the
degree-drop hyperplane, impossible. Thus the outputs of the
quartic lines have constant nonzero leading coefficient.
If $w_b=A((X+b)^4)$ had degree 5 through 31, their distant
tails would belong to the regular image by the corresponding
ordinary axis after dilation. This includes degree 31 by
[the degree-drop estimate](BOUNDARY-AXES.md), and degrees 5 through
30 by [ALL-LINES](ALL-LINES.md). Hence $A(\Pi_4)\subseteq \Pi_4$
by spanning. Their cubic entry after output centering must
vanish by the cubic axis, so whenever $w_b$ is not quadratic
or lower, its degree is four and
$$
        \frac{[X^3]w_b}{4[X^4]w_b}
                  =\frac{(A T_b y)_1}{(A T_b y)_0}.               \tag{2}
$$
The right side uses binomial coordinates.

If $A(\Pi_4)\subseteq\Pi_2$ the rank is at most $28+3=31$.
Otherwise (2) applies for all but finitely many $b$.
If the two leading functionals are proportional then all $w_b$
are in the same four-space consisting of one centered quartic
and $\Pi_2$. The high quotient has rank at most 27 since its
leading two rows are dependent. Including the entire low space of dimension five gives rank at most 32. This proves the automatic rank assertion.

Now suppose the two leading functionals are independent and (2)
applies generically. Write $c(b)$ for its left side. The
functional $(A x)_1-c(b)(A x)_0$ annihilates an open set on
the monic hyperplane with first entry $b$. It is therefore a
multiple of $x_1-bx_0$. A constant $c$ would contradict
independence. Using two distinct values gives both functionals
in $\langle x_0,x_1\rangle$. Nonvanishing of the first at all
translations gives $(Ax)_0=\alpha x_0$, $\alpha\ne0$. The
output center is then an invertible affine function of the input
center. Normalize as stated.

The remainder of the argument assumes only that the first two
rows are normalized. Adding any quadratic to a gap point preserves
the gap. The same active tail tests as above give
$A(\Pi_2)\subseteq\Pi_2$, since no fixed quartic can have zero
centered cubic at every center. Also
$[X^3]w_b=4b[X^4]w_b$. Comparing the quadratic coefficient
in $b$ and using $A(\Pi_2)\subseteq\Pi_2$ gives
$[X^4]A(X^3)=0$. Thus the last two rows 28 and 29 are
triangular, and the rows through 27 do not read columns above
27. The last three rows 30 through 32 can be suppressed after
any operation, since they are free and do not affect the others.

## 2. Extraction of a sparse map

Assume that some higher row is not triangular. Let
$$
          \mu=\max\{k/j:A_{jk}\ne0,\quad 2\le j\le27\}>1 .
$$
Apply $\delta_{t^{-\mu}}A\delta_t$ as $t\to+\infty$.
This preserves $B$ in the limit and has the form
$$
       Qx=x_0 e_0+\sum_{j\in J} a_j x_{\mu j}e_j,\qquad
           2\le j<\mu j\le27,\quad a_j\ne0,                       \tag{3}
$$
where $e_j$ is the binomial coordinate vector and $J\ne\varnothing$.
Here $x_0=1$ for all our tests. Among all maps of form (3)
preserving $B$, choose one with least support size. A singleton
is impossible by applying it to $T_1 e_0$, since $e_0\in B$
by shrinking a monic gap point, and each ordinary axis is regular.

Put $T(j)=\max\{k\in J:k\le\mu j\}$. In $Q T_b Q$ the
lowest power of $b$ in row $j$ is $\mu j-T(j)$, with
nonzero coefficient on column $\mu T(j)$. Set
$$
                 \rho=\min_{j\in J}(\mu j-T(j))/j.
$$
After the output dilation $\delta_{b^{-\rho}}$, let $b\downarrow0$.
Only minimizing rows survive. Their column indices are exactly
$\mu(\mu-\rho)j$, so the limit has form (3) with new ratio
$\mu(\mu-\rho)>1$. If some $T(j)>j$, the largest row cannot
be minimizing and support has strictly decreased. We conclude
that for consecutive rows
$$
                             \mu j_i<j_{i+1}.                     \tag{4}
$$

## 3. Unipotent maps on the surviving subspace

Restrict to $E=\langle e_0,e_j:j\in J\rangle$. All maps used
on $E$ need only preserve $B\cap E$. In particular the
following need not be invertible on the full space. For $b>0$
use $\delta_{b^{1-\mu}} Q T_b$. It maps $E$ into itself.
By (4) its limit at zero is diagonal with entries
$d_j=a_j\binom{\mu j}{j}$, and $d_0=1$.
Let $\alpha=\max |d_j|^{1/j}$. Taking even powers, applying
the corresponding dilation $\delta_{\alpha^{-2m}}$, and
precomposing with $Q$, gives in the limit a map of form
(3) supported on the maximizing entries. Thus all maximize.

Normalize $Q$ by $\delta_{1/\alpha}$. The limiting diagonal
is now its own inverse. Using negative $b$ and
$\delta_{|b|^{1-\mu}}$ gives the same diagonal multiplied by
$(-1)^{\mu j-j}$ in row $j$, so the extra sign diagonal
also preserves $B\cap E$. Removing the appropriate limiting
diagonal after either sign of $b$ leaves
$$
       U_b[j,k]=\frac{\binom{\mu j}k}{\binom{\mu j}j}b^{j-k}
              \quad(k\le j,\ j,k\in\{0\}\cup J),                 \tag{5}
$$
with zero entries for $k>j$. These are unipotent, with
$U_b[0,0]=1$.

Write $J=\{j_1<\cdots<j_m\}$, $j_0=0$. The coordinate
$j_\ell$ of $U_1^N e_0$ is a polynomial of degree exactly
$\ell$ in $N$. Its leading coefficient is
$\prod_{i=1}^\ell U_1[j_i,j_{i-1}]/\ell!>0$ by the binomial
expansion. Dilation by $N^{-\max_\ell\ell/j_\ell}$ keeps
exactly the maximizing rows. A single maximum is impossible
by the ordinary axis test.

## 4. Finite integer check and signed limits

[ascending_compression.py](ascending_compression.py) enumerates only
the integer supports and rational matrices, independently of any
circuit inverses. For $\mu=p'/q'$ in lowest terms, each row
is $q'a$ and its source is $p'a\le27$, with $a>0$ integral.
The next $a$ must be strictly larger than $p'a/q'$ by (4).
At least two rows give $2\le p'\le13$. These bounds explain
the entire loop. The counts are as follows.

* Of 195 supports with at least two rows, 122 have a unique
  maximum and 73 have several maxima.
* In each of these 73, the maxima are precisely an initial
  segment $j_i=ih$, $1\le i\le L$, with $h=j_1$,
  $p=\mu h$. Later rows, if any, disappear in the limit
  of §3. Thus (1) is exactly the limit when $h,p$ are
  both even. These ten supports give seven distinct targets.
* On the remaining 63 supports the first $L$ consecutive
  differences from $j_0=0$ are $h$ and all later
  differences are at least $2h$. The signed argument below
  gives a single ordinary axis on each of them.

For the latter claim write
$$
             U_b=I+b^h N+b^{2h}P+o(|b|^{2h}),\qquad
                         M=P-N^2/2.
$$
The matrix $N$ is supported on the initial consecutive steps
of size $h$. The full real group $\exp(tN)$ preserves
$B\cap E$. For $t\ge0$ take powers with $b^h=t/m$.
For $t<0$ use negative $b$ if $h$ is odd. When $h$
is even, $p$ is odd and the extra sign diagonal of §3
conjugates $N$ to $-N$ on those initial steps. This gives
the required other sign. Then
$$
           \exp(-b^h N)U_b=I+b^{2h}M+o(|b|^{2h})
$$
gives $\exp(tM)$ for $t\ge0$ by another power limit.
The entry $M[2h,0]$ is nonzero, as checked in the script.

Let $d$ be largest with $W=\operatorname{ad}_N^d M\ne0$,
where $\operatorname{ad}_N M=NM-MN$. The sequence ends because
each commutator raises the row minus column by $h$. Then
$$
     \exp(sN)\exp(d!s^{-d}M)\exp(-sN)\longrightarrow\exp(W)
                   \qquad(s\to+\infty)
$$
by the finite formula for the conjugated exponent. Only
nonnegative multiples of $M$ have been used. The rational
checks of the script give 41, 9, 11 and 2 supports at
$d=0,1,2,3$, respectively. In every case $W e_0$ is
nonzero in just row $(d+2)h$, and $W^2 e_0=0$.
Consequently $\exp(W)e_0$ is on a regular ordinary axis,
a contradiction. This proves triangularity through row 29.

## 5. The second and third rows

Work with the actual normalized operator $A$ sending the
open gap into itself. Let $\lambda_2,\lambda_3$ be its
diagonal entries in those rows. For any centered monic
$y\in H$ the centered third coefficient of $A^m T_b y$
as a polynomial in $b$ has cubic coefficient
$$
                  \lambda_3^m-3\lambda_2^m+2 .
$$
This must vanish, since no gap point has zero centered third
coefficient. Taking $m=1,2$ gives $\lambda_2=\lambda_3=1$.
Now take $y_2y_3\ne0$. At any fixed $b$ the same centered
coefficient for $A T_b\delta_t y$ is
$$
                  y_3 t^3+D(b)y_2 t^2+P_3(b).
$$
It is nonzero for every $t\ne0$, so $P_3(b)=0$ and
$D(b)=0$. By direct expansion, writing
$(Ax)_2=x_2+c x_1+h x_0$ and
$(Ax)_3=x_3+d x_2+e x_1+f x_0$, we have
$D=d$, $P_3=(d-3c)b^2+(e-3h)b+f$. Thus $c=d=f=0$
and $e=3h$. This gives exactly the leading block used in
[GAP-RIGIDITY](GAP-RIGIDITY.md). The proof of this final step needs
preservation of the open gap. The sparse limits in §§2–4
need only preserve its monic closure.

## 6. Rational profiles and audit

The positive cases of §4 use
$\alpha=\binom{32}h/\binom ph$. Apply $\delta_{\alpha^{-1/h}}$
to (1). This puts the first nonleading ordinary coefficient at
one. The other nonzero coefficients through degree three are given
exactly by
$$
 \binom{32}{\ell h}\,\alpha^{-\ell} x_{\ell h}
                        \quad(2\le\ell\le L).
$$
The [profile checker](sparse_profiles_32.py) takes four existing
[axis seeds](../degree32/function-field-abc/J15/axis-seeds.txt)
of A at degrees $32-h$ and uses ten integer Newton proposals.
With the active chart and fixed preconditioner convention of
[GAP-RIGIDITY §6](GAP-RIGIDITY.md), it checks the full targets
using the ordinary product, with
$$
 \|P\|_\infty<2^{32},\quad
 \|P(F(z_*)-y_*)\|_\infty<2^{-110},\qquad
 \sup_{\|z-z_*\|_\infty\le2^{-64}}\|I-PDF(z)\|_\infty<1/4
$$
and all guards nonzero throughout. This gives actual regular
programs, with the remaining low entries adjustable as before.
The rational antichain calculation and the seven profile
certificates are in the [local replay](ascending-compression-replay.txt).
The symbolic computation is on the finite supports of the
limiting operator. It neither searches for a missing target
nor restricts the original competing histories.

For the rank distinction in §1 it is essential to count all five
low rows when the leading functionals are dependent. A linear
combination of high input columns can drop into that space and
supply a low output absent from $A(\Pi_4)$. The rank argument by
itself gives the automatic hypotheses only at full rank.

## 7. An intrinsic consequence

If the full closed six-product output cone is proper, its complement
in the vector space equals the exact-degree gap by the degree-drop
theorem. Every invertible linear symmetry of the cone permutes that
gap. Thus on the quotient modulo $\Pi_2$ it is, up to a nonzero
scalar, an affine input change followed by the indicated quartic
shear. In particular it induces no new transformation on the
centered active coefficients beyond the ordinary dilation.

This is a necessary condition for a symmetry of the **full**
cone. On the smaller union of the three dominant closures the
description is also sufficient for an invertible linear map with
the indicated normalized form. Indeed every full-degree member
there can change the three low entries and the centered quartic
freely, and the inverse does so as well. The degree-drop face is
in that union. No claim of sufficiency for nondominant exceptional
images is needed. No assertion that a gap exists is made.
