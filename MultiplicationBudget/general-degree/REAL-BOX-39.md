# Testing actual lower programs on a compact boundary

This is a product comparison from degree 44 at seven products to degree 56 at eight. It uses [SKEW-SLICE](SKEW-SLICE.md), the two identities in [RESIDUE-SCALAR §§1–3](RESIDUE-SCALAR.md), and the elementary estimate for dominant charts in [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). It does not use a derivative comparison or complex inverse data.

The main test concerns a bounded region in 48 **real** variables. At one central value of the nine test variables it isolates a regular lower program. The other requirement tests only lower solutions on the boundary of that region. Other lower sheets can appear, coalesce, leave the region or escape throughout the comparison. In particular the test does not require a single regular lower selection over a ball, a sign shared among all maximizing responses or interpolation at every complex inverse.

**Conditional comparison.** The hypotheses in §3 imply
$$
                  \mathcal E_{56}\le C \mathcal E_{44}^{\,2/53}.      \tag{1}
$$
The two errors use the full real same-degree closures. The coarser version with target-dependent bounds still implies $\mathcal E_{44}=0\Rightarrow \mathcal E_{56}=0$. We have not proved that the boundary test succeeds for all targets.

## 1. Bounded data and the lower target

Take monic targets $N$ in a fixed compact ball of the slice $\Sigma_{56}^{1}$ containing the bounded representatives of [SKEW-SLICE §1](SKEW-SLICE.md). More precisely use the intersection of the slice with an ambient closed ball of sufficiently large radius. The estimate below only needs a dense subset there. Write $b=N_{55}/56$ and work with $N_c=N(X-b)$ in the centered variable. Set $E=\langle1,X,X^2,X^4\rangle$.

On a neighborhood $O$ of $0$ in $\mathbb R^9$ use a continuous choice of trial data, with $v\in O$ and
$$
 \begin{aligned}
 L&=X^4+dX^2+eX,\quad
 H=X^8+h_6X^6+h_5X^5+h_4X^4+h_3X^3+h_2X^2+h_1X,\\
 D&=H(L+j)+f,\qquad f\in E,\qquad q=\pi_D N_c.
 \end{aligned}
$$
Require the exact identities
$$
 \begin{aligned}
 [N_c]&=5[H]+4[L],\qquad [q]=4[H]+3[L],\\
 0&=\operatorname{res}\frac{(L+j)N_c}{D}.
 \end{aligned}                                                       \tag{2}
$$
The brackets are logarithmic drops $2,3,5$. The entries $d,e,h_i,j,f$ are to be bounded by a fixed $M$. One may use all nine local divisor coordinates in [RESIDUE-SCALAR](RESIDUE-SCALAR.md), but independence is not required in the proof. That result in particular supplies real bounded trial patches of (2) at every target. The bound for this last fact may be made uniform on the compact target set by choosing simple roots at each center, continuing the patch in $N$, shrinking, and taking a finite subcover. No such automatic assertion is made for the boundary test below.

Take also a bounded continuous $U=U_E+\alpha H$ with $U_E\in E$, all its basis coefficients bounded by $M$. Define
$$
                     x(v)=\operatorname{act}(q-U),
$$
where $\operatorname{act}$ retains the 39 centered monic entries of degrees $3,5,\ldots,42$. One can always use $U=0$. In the skew-slice version take the unique $U$ making $(q-U)(X+b)$ a monic member of $\Sigma_{44}^1$. This is available when the contrast of [SKEW-SLICE §4](SKEW-SLICE.md) is nonzero. On any compact patch with the guard separated from zero the required bound follows by continuity. Thus the test can use the actual normalized lower output of the twelve-parameter construction [SKEW-SLICE (7)](SKEW-SLICE.md).

## 2. Nine real responses and a stability estimate

Let $z$ be any real seven-product ordered program in the ordinary dominant chart in the centered variable, omitting the four final readouts in $E$. It has 39 parameters and active output $F(z)$. Use tildes for its actual prefix $\widetilde H,\widetilde L$, and write $\widetilde V=E+\langle\widetilde H,\widetilde H\widetilde L\rangle$, $\widetilde W=\widetilde V+\langle P_1,P_2\rangle$, where $P_1,P_2$ are its two distinct real marks. Define the actual divisor
$$
                  \widehat D=\widetilde H(\widetilde L+j)+f .
$$
It lies in $\widetilde V$. Take as first five responses the differences
$$
            \widetilde h_i-h_i,\qquad i=6,5,4,2,1 .                \tag{3}
$$
To obtain the other four responses, in $\Pi_{11}$ match $\rho_{\widehat D}N_c$ by the residue of an actual readout $w\in\widetilde W$ on rows $0,1,2,4,8,10,11$, using the columns of $1,X,X^2,X^4,\widetilde H,P_1,P_2$. On the open set of nonzero pivot minor let
$$
       B=\rho_{\widehat D}N_c-\rho_{\widehat D}w,\qquad
              (B_9,B_6,B_5,B_3)                                  \tag{4}
$$
give the final four responses. Denote the resulting vector by $\mathcal R(v,z)$.

**Stability at a zero.** Suppose $\mathcal R(v,z)=0$ and
$$
             F(z)=x(v)+\Delta,\qquad \|\Delta\|\le1 .
$$
Then
$$
                 \operatorname{dist}(N_c,K_{56,39})
                                  \le C(M)\|\Delta\|,               \tag{5}
$$
where $K_{56,39}$ is the closed image of actual history 39. The constant also uses the fixed target box. It does not require any uniform bound on the parameters of the real program $z$, the inverse of the residue matrix, or the size of $w$.

Indeed $U$ has no effect on the three head entries of $q$. Logarithmic drops of the lower output are $4[\widetilde H]+3[\widetilde L]$, while those of $q$ are given by (2). Thus the first two equalities in (3) first give $\widetilde L-L=O_M(\|\Delta\|)$. The fifth drop now gives $\widetilde h_3-h_3=O_M(\|\Delta\|)$ since the quartic fifth logarithmic drop is $-de$. All remaining coefficients were matched in (3). In particular $\widehat D-D=O_M(\|\Delta\|)$ in norm. The actual residue difference $B$ has only its seventh entry left. By [RESIDUE-SCALAR (2)](RESIDUE-SCALAR.md) its value is
$$
      B_7=\operatorname{res}\frac{(\widetilde L+j)N_c}{\widehat D},
$$
since the residue of an old readout has zero functional for the actual prefix. This single row equals $O_M(\|\Delta\|)$ by (2) and the polynomial dependence of Laurent coefficients on monic inputs.

Restore the low $E$ readouts of $F(z)$ to agree with $q-U$ there, and add $U_E+\alpha\widetilde H$. The resulting true readout $\widetilde q$ differs from $q$ by $O_M(\|\Delta\|)$. Finally use
$$
              \widehat D(\widetilde q-\pi_{\widehat D}w)+w
                         =\widehat D\widetilde q+\rho_{\widehat D}w .
$$
This needs just one further multiplication since $\pi_{\widehat D}\widetilde W\subseteq\widetilde V$. Its error is bounded by
$$
                \|B\|+\|\widehat D\|_1
                     \|\widetilde q-\pi_{\widehat D}N_c\|,
$$
proving (5) by polynomial dependence of the quotient on bounded data. This last correction is important when $\Delta\ne0$.

## 3. Boundary hypothesis and proof

Fix $\epsilon_0\in(0,1]$. For every tested $N$ choose bounded data as in §§1–2. Require the following for **each** regular real ordered lower program $z_0$ with
$$
             \|\Delta\|<\epsilon_0,\qquad \Delta=F(z_0)-x(0),
$$
and nonzero pivot minor at $v=0$. This is a conditional test on these points. It is not required to show their existence separately.

There is a bounded open region $\Omega$ in the 48 coordinates $(v,z)$, containing $(0,z_0)$, with closure inside the domain of the trial data, the true chart and the pivot guard. Require
* $(0,z_0)$ is the unique solution of $v=0,\ F(z)=F(z_0)$ in $\overline\Omega$.
* On $\partial\Omega$, whenever $F(z)=x(v)+\Delta$, require $v\ne0$ and
$$
                       Q(v,z)\mathcal R(v,z)\notin
                                      -\mathbb R_{\ge0}\,v          \tag{6}
$$
for a continuous invertible real matrix $Q$ on the closure. The identity or any constant preconditioner is allowed. For example, positivity of the dot product with $v$ suffices.

These are real conditions on the lower solutions at the anchor and the boundary. The chart and pivot guard on the whole box can instead be imposed as follows. With continuous true coordinates on the closure, use determinant numerators for (4), multiplying the four discrepancies by the pivot determinant. Require the pivot guard only at a common zero of those responses and (3) on $F(z)=x(v)+\Delta$. In this variant use the modified response throughout (6). The point of using actual coordinates is that nonregular lower solutions are allowed in the interior.

The proof is the straight homotopy
$$
   \left((1-t)v+t Q(v,z)\mathcal R(v,z),\quad F(z)-x(v)-\Delta\right)
                \qquad (0\le t\le1).
$$
Condition (6) excludes boundary zeros throughout. At $t=0$ the degree is $+1$ or $-1$. Indeed the only zero is $(0,z_0)$, and one can homotope $x(v)$ to $x(0)$ in the second block because the first block forces $v=0$. This also avoids any differentiability assumption on the trial data. Now use the regularity of $F$ at the one anchor. Homotopy invariance yields a zero at $t=1$, which meets (5). More generally one can replace uniqueness by any certified nonzero degree of the anchor system on the slice at zero.

## 4. Removing the anchor assumption using the sending budget

For bounded $x(0)$ the seven-product error gives
$$
           \inf_{z_0}\|F(z_0)-x(0)\|\le C_0(M)\mathcal E_{44}.
$$
Here the infimum is over actual regular real programs with the pivot guard at the fixed initial trial. Use the polynomial avoidance bound for the supplementary images and monic centering as in [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). The additional pivot guard removes only a proper algebraic locus. In fact at any actual prefix with nonzero residue guard take the marks $(\widehat D+\widetilde H)^2$ and $(\widehat D+\widetilde H)(\widehat D+X^2)$. Their residues modulo the first five columns have independent rows 11 and 10. Constants in the factors can be removed by $\widetilde V$ readouts. Regularity and the nonzero minor therefore hold together on an open dense set of the ordered program coordinates. This shows why no assumption on all ordered real branch counts at the initial target is needed.

If $C_0(M)\mathcal E_{44}<\epsilon_0$, take the infimum of (5) using the guaranteed response zeros. This gives a uniform bound $C_1(M)\mathcal E_{44}$ at all the tested centered targets. Undo their bounded centering translation and extend to the compact slice by density. The return estimate [SKEW-SLICE §2](SKEW-SLICE.md) gives (1). Larger sending errors require just the unit bound and the fixed threshold $\epsilon_0/C_0(M)$. If the data bounds and positive threshold may depend on $N$, the same proof at each target when $\mathcal E_{44}=0$ gives qualitative transmission.

The boundary hypothesis is finite-dimensional. For example one can prescribe a finite menu of boxes or polynomially described bounded regions with parameters depending on the anchor, use rational trials or algebraic trial branches specified by inequalities, and require constant invertible $Q$. All tests are then semialgebraic, including the universal boundary implication, without an unknown real inverse chosen over the interior. The existence of such regions for all tested targets remains open.
