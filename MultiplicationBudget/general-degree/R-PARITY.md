# Both parities of both signs of the A difference at degree 32

Consider a general monic centered target of degree 32, with free
slots E at $0,1,2,4$. Count normalized *real ordered* A solutions
once per exchange orbit by taking $q>0$. Use the common-prefix
normalization of the A ending
$$
  T=HL,\qquad G=H(L+\omega)(e+\gamma),\qquad
  N=qT+jH+U,\quad \delta=j/q,\qquad r=\omega-\delta .
$$
Here U has only free slots, H is the canonical constant-free octic,
and N denotes the positive-degree part of the half-difference.
Write $n_+,n_-$ for the numbers in the two classes $r>0,r<0$.
The same statement holds if r is multiplied by a positive constant.

**Result.** Each of the four values of
$(n_+\bmod2,n_-\bmod2)$ occurs on a nonempty real open set of
general targets. In particular there is no mod-two guarantee of a
real solution from this split, even if the centered target is
general and one counts all regular real branches. This does not
say the two integer counts or signed degrees can vanish together.

## 1. Fixed earlier results and conventions

Use the following references in MultiplicationBudget, keeping their
normalizations distinct.

* At commit 60ad4508145f2bbc4205532f4c34afde25eee69c use
  [J14](../degree32/function-field-abc/J14/README.md) §2 for the original
  ordered solution chart and [weighted degree](../degree32/function-field-abc/DIRECT-MF-19/WEIGHTED-DEGREE.md)
  (under the same function-field-abc directory), §§1–3, for
  the primary p wall. In particular §1 equation (2) and the
  coordinate changes following it are used here. Sections 2–3
  give the single-branch crossing at a general real wall point
  with $q>0,\ p=0,\ vk\sigma\ne0$. It is transverse to the
  $Y_3$ line. The distinguished branch changes p sign while
  the other markings remain nonzero. All other normalized real
  branches remain regular with their markings unchanged. This
  last fact, including the exclusion of other real limits, is
  essential. A calculation of a Jacobian at just one point of
  the wall would not suffice.
* At commit ebd7f53001554bc0566b20fc881f3adabeaf2797 use
  [joint real test](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/joint-real-test.md), signed discriminant
  convention, and the theorem of [the A real norm](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-real-norm.md). The dependence
  on the labels follows from its §1, the main theorem of
  [vertical degree](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-vertical-degree.md) and the two monic sextics of [the high norm](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-high-norm.md).
  Write $S=[\sqrt Y]_+,\ R=Y-S^2,\ \tau=R_{15}$. The formula is
  $$
    (-1)^{n_++n_-}=\operatorname{sgn} P_A,\qquad
    P_A=\tau\,\Xi\,\Psi(S_3)\,
      f_\Sigma(R_{11}/\tau;R_{14}/\tau,R_{13}/\tau)
      f_\Upsilon(R_{11}/\tau;R_{14}/\tau,R_{13}/\tau).
                                                                  \tag{1}
  $$
  The two sextics are monic in their first variable and their
  remaining data use only the seven high S labels
  $S_{14},S_{13},S_{12},S_{11},S_{10},S_9,S_7$ and the
  indicated ratios. The nonzero factor $\Xi$ uses only these
  seven S labels. The polynomial $\Psi$ is monic of degree 51
  in $S_3$ over the same seven-label field with
  $S_8,S_6,S_5,S_4$ adjoined.

In fact the signed discriminant in the second reference has sign
$(-1)^{a_A/2}$ for the number $a_A$ of ordered real solutions
on the full chart. On the good set $a_A=2(n_++n_-)$. The exchange
changes both q and j signs and preserves r. The free readouts add
no multiplicity. One may use (1) on the reduced chart by taking
general values of the four free slots, since the formula and the
reduced count are independent of them.

To compare the two octic and degree-twelve bases, write C and
$T_0$ for the respective reduced representatives of J14 and put
$T=T_0+\theta C\bmod E$, $H=C\bmod E$.
Comparison in the half-difference gives $j_0=j+q\theta$.
Comparison in the mean at degrees 10 and 9 gives
$\omega_0=\omega+\theta$, with subscripts 0 referring to J14.
Indeed the difference between the means after removing the
degree-twelve and lower readouts has the varying term
$(\omega+\theta-\omega_0)Ce$ modulo degree eight. At general
points at least one of the degree-ten and degree-nine slots after
subtracting its degree-twelve head by $T_0$ is nonzero.
Thus
$$
             j_0-q\omega_0=j-q\omega=-qr .
$$
Equivalently this follows by replacing T by its reduced representative
in the unreduced product first, then subtracting the old-space
correction. WEIGHTED-DEGREE §1 gives exactly
$j_0-q\omega_0=2pv/k$. Consequently
$$
                     \operatorname{sgn}r=-\operatorname{sgn}(pvk)
                         \qquad(q>0).                              \tag{2}
$$
All these comparisons are needed only on the general target sides
of the wall. There is no assumption of a finite value of the
original chart parameters on the wall itself.

### Why the finite locus does not suffice

There is a short dimension proof that $r=0$ is impossible for
finite normalized A parameters at *general high data alone*.
This is related to the excluded triple-zero locus in
[J44AQ §1](../degree32/function-field-abc/J44AQ/README.md).
Absorb the T readout into the constant term of the half-difference
and write $P=N'/q$, $F=e+\gamma$. Then $r=0$ implies
$$
    Y=(FP+V)^2-KP^2+\rho H\bmod E,\qquad K=q^2 ,
$$
with P monic of degree 12 missing 11 and V through degree 8 missing 7.
The 23 slots $30,\ldots,9,7$ are independent of $\rho H$ and
use at most $11+3+8+1=23$ parameters from $P,F,V,K$.
But the change
$$
        P\mapsto P+sF,\qquad V\mapsto V-s(F^2-K)
$$
changes the output by $2sKV-s^2K(F^2-K)$ through degree eight
with slot seven zero. One may fix the quartic coefficient of P by
this translation, so the specified projection has dimension at
most 22. Also $q=0$ would force $\tau=0$ since the square of the
half-difference would have degree at most 16 and no degree-15 term.
Thus neither exceptional event permits a finite change of sign
along a general fixed high fiber. The following calculation shows
why this observation does not make parity invariant at infinity.

## 2. Moving $S_3$ freely on the wall

Use the primary $p=0$ parameters of WEIGHTED-DEGREE (2).
To distinguish its readout from r write that readout as b. Thus
$$
                 Y=M^2-N^2+bN+\sigma\mathcal D\bmod E .
$$
The independent coordinates of M include $M_3$. The seven higher
fixed coordinates used to construct N and $\mathcal D$ exclude
$M_3$, and (2) there shows neither N nor $\mathcal D$ depends
on it. In particular the entire affine line $M\mapsto M+sX^3$
stays in the primary wall parameter space. No other wall coordinates
are moved. Choose compatible representatives of Y including the
four free slots. Then exactly
$$
  Y(s)=Y+2sX^3 M+s^2X^6,\qquad
  S(s)=S+sX^3,\qquad R(s)=R+2sX^3(M-S).                              \tag{3}
$$
Indeed $\deg(M-S)\le8$, since the correction to $M^2$
has degree at most 24. Its top comparison gives
$2(M_8-S_8)=q^2$, since $-N^2$ contributes $-q^2$ there.
The proposed remainder in (3) has degree at most 15, proving
the square-root assertion by uniqueness. In particular
$$
 R_{15..12}(s)=R_{15..12},\qquad R_{11}(s)=R_{11}+s q^2 .
$$
The sign of this slope is positive. A different choice of the
free readout slots cannot affect the equations just used.

Choose the other wall parameters generally, with $q>0$.
The nineteen-label rational coordinates of WEIGHTED-DEGREE §3
show that the seven high labels, the other coefficients of $\Psi$,
and the three fixed remainder labels can be taken general. In
particular $\tau\Xi\ne0$ and the fixed denominators in (1)
are nonzero. Generic exclusions on the wall can remove only
finitely many s on a general such line: the wall is an open of a
coordinate hyperplane and we varied the free coordinate $M_3$.
For any semialgebraic exceptional set of smaller dimension in that
argument one may first remove its proper Zariski closure.

As $s\to\pm\infty$, the product of the two monic sextics
has positive sign on both tails. Meanwhile $\Psi(S_3+s)$
has opposite signs on the tails. Consequently the explicit
rational expression $P_A$ takes both strict signs at proper
general crossing points. Here we evaluate that expression on
the wall, not the discriminant of an exceptional fiber.

## 3. The four open sets

Through each selected crossing vary $R_3$ alone. By (1) its
expression does not change. Take the two adjacent general
targets. The single branch flips its r sign by (2), so the parity
pair changes by $(1,1)$ in $\mathbb F_2^2$. When $P_A>0$
the total is even and the two sides give $(0,0),(1,1)$ in
some order. When $P_A<0$ the two sides give $(0,1),(1,0)$.
All strict signs and the regular finite counts persist on open
sets. As usual one deletes any additional proper algebraic
exceptional loci on the two sides. This proves the result.
