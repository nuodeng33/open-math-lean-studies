# O8 — a linear second-height cutoff for mixed pairs

Use the [linear trajectory theorem](MIXED-LINEAR-TRAJECTORY.md),
including its unscaled Gram bound $\|C\|\le R$, length five,
$0<\varepsilon<110/239$, prescribed rays, convergence and
eventual negative readouts, two recurring ties, exactly two
survivors and absolutely continuous initialization. All constants
below may depend on the data and the fixed cap.

**Improvement.** In that theorem replace the restriction
$h_2\ge K\sqrt{\eta}$ by
\[
                              h_2\ge K\eta .                    \tag{1}
\]
Here $K$ is sufficiently large and the fixed step is sufficiently
small. The remaining mixed class can be further localized to
\[
               h_2<K\eta,\qquad A_1/A_2\le K'\eta             \tag{2}
\]
at a set of times of positive lower density, up to a null set. There is no lower bound
on the first height $h_1$ and no spectral gap assumption.

The proof uses only the first two levels of the symmetric
pairing. It does not impose an eventual period.

## 1. Pairs of opposite pairs

Write $A=A_1$ temporarily, $g=\tau_1/2$, $s=\operatorname{sgn}Z_1$
and $y=Z_1/(\eta g A)$. On a tail, successive pairs of
physical steps have first signs $s,-s$ by the
[first pairing argument](MIXED-QUADRATIC-APPROACH.md#1-estimates-along-each-trajectory).
At all physical steps $y$ is bounded and the cited ratio
formula gives
\[
  A'/A=1-d+\eta^2 \tau_1^2(1/8-|y|/4)+O(\eta^3),
                        \qquad d\asymp\eta .
\]
At aligned pair starts set $D=A-A'>0$. Use $+$ for the
next pair start. Then
\[
 Z_{1,+}=Z_1-s\eta g D+o_i(\eta g D),\qquad
                  D_+/D=1-2d+O(\eta^2).                       \tag{3}
\]
The first error is a time error at a fixed step and can
be made at most $\eta^2$ times the stated scale, by the
normal estimate (6) of the linear trajectory proof. Thus
$y_+=y+O(\eta)$ since $D/A=O(\eta)$ and $A_+/A=1+O(\eta)$.
This implies $D_+/A_+-D/A=O(\eta^3)$ by the displayed
formula and the Lipschitz absolute value. Divide by
$D/A\asymp\eta$ and use $A_+/A=1-2d+O(\eta^2)$ to get (3).

Now $z=Z_1/(\eta g D)$ has the sign $s$ and
\[
  z_+=\frac{z-s+O(\eta^2)}{1-2d+O(\eta^2)} .
\]
If pair signs eventually stay the same, their word is
periodic in physical time. In that case $Z_1$ at the
pair starts has magnitude comparable to $\eta A$. Sum
the first equation of (3) to the zero limit using
$D\asymp\eta A$ and the two-sided ratio bounds. This
contradicts the positive-frequency assertion
[(9) of the linear trajectory proof](MIXED-LINEAR-TRAJECTORY.md#4-measuring-contacts-with-the-first-rows-own-scale)
since $P_1/A\to0$. Thus this case is null.

Otherwise after a late sign change the absolute value
of $z$ is bounded by $1+O(\eta)$, and on bounded inputs
$z_+=\beta(z-s)+O(\eta^2)$ with $\beta=(1-2d)^{-1}$.
The [opposite-pair argument](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
applies since the error is $o(\beta-1)$. The alternating
case already gives opposite pair signs. On the resulting
alignment the signs occur in blocks
\[
                             (s,-s,-s,s).                      \tag{4}
\]
The alignment may begin at either parity of pair starts.

## 2. A second difference of the linear correction

Return to the original notation $A=(A_1,A_2)$ and $D$
for the transverse coordinates. Use $S,P_j,R_j$ from
[the height estimates](MIXED-LINEAR-TRAJECTORY.md#2-uniform-sizes-on-the-two-rays)
and the correction $v_i$ and local remainders $e_i$ from
[the product argument](MIXED-LINEAR-TRAJECTORY.md#3-matching-the-actual-trajectory-to-a-linear-one).
All their estimates before (8) are independent of the
second-height condition. At arbitrary physical steps,
writing $\Delta f_i=f_{i+1}-f_i$, they give
\[
 \begin{split}
 \|\Delta v_i^{(1)}\|+c\|\Delta v_i^{(2)}\|&\le C'\eta R_{1,i},\\
             |(v_i)_{Z_1}|&\le C'(P_{1,i}+\eta R_{1,i}).
 \end{split}                                                    \tag{5}
\]
For the second inequality sum into the future with
opposite pairs. There is at most one unpaired initial
step, costing $O(\eta R_{1,i})$.

We need
\[
                 |(\Delta e_i)_{A_1}|\le C'\eta^2 R_{1,i}.    \tag{6}
\]
For a training input write $z_j$ for its current rectified
gate and $\bar z_j$ for its limiting one. On a tail
\[
 |z_j-\bar z_j|\le C'A_j,\quad |\Delta z_j|\le C'\eta A_j,\quad
                    \bar z_j\le C'h_j .
\]
The middle inequality follows from the hidden update
and Lipschitz rectification, even across a change of mask.
Put $f=-\sum_j A_j z_j$ and $f_0=-\sum_j A_j\bar z_j$.
The bounds give $|f|=O(S)$, $|\Delta f|=O(\eta S)$,
$|f-f_0|=O(\|A\|^2)$ and
$|\Delta(f-f_0)|=O(\eta\|A\|^2)$, using
$\|A\|^2\le S$ on a sufficiently late tail.
For the signed logistic coefficient $\phi$ of this input,
the readout remainder divided by the step, up to an
overall sign, is the sum of terms of the form
\[
 (z_1-\bar z_1)(\phi(f)-\phi(0))+
 \bar z_1\big(\phi'(0)(f-f_0)+
               \phi(f)-\phi(0)-\phi'(0)f\big).
\]
The constant half-gradient is already in the prescribed
linear step, since each gate equals its linear extension
there. The final Taylor remainder varies by $O(\eta S^2)$
by the mean-value theorem. Hence the displayed expression
varies by $O(\eta P_1+\eta h_1\|A\|^2)$, proving (6).

Write $a_i=(v_i)_{A_1}$, $z_i=(v_i)_{Z_1}$ and
$b_i=(Gv_i)_{A_1}$ using the fixed matrix $G$ of that proof.
The correction equation gives
\[
              \Delta a_i=\eta b_i-\eta g s_i z_i-(e_i)_{A_1}.
\]
Here $|\Delta b_i|\le C'\eta R_{1,i}$ by (5), including
the cross coefficient $c$. Bounding the two normal terms
separately in (5) and using (6) gives
\[
       |\Delta^2 a_i|\le C'(\eta P_{1,i}+\eta^2 R_{1,i}).      \tag{7}
\]
No cancellation between the two normals was assumed.

## 3. The improved normal estimate

In a complete block (4) the sum of the four signed $a$
values is
\[
   s(a_i-a_{i+1}-a_{i+2}+a_{i+3})
                         =s(\Delta^2 a_i+\Delta^2 a_{i+1}).
\]
From any sufficiently late **pair** start there is at
most one initial pair outside these blocks. Its signed
sum is $O(\eta R_{1,i})$ by (5). Since $c_{1,k}=-s_k/2$,
summing (7) and using geometric decay at rate comparable
to $\eta$ gives
\[
   (v_i)_{Z_1}=\sum_{k\ge i}(e_k)_{Z_1}
                  +O(\eta P_{1,i}+\eta^2 R_{1,i}).            \tag{8}
\]
The first term is negative of magnitude comparable to
$P_{1,i}$. Since $R_1/P_1\le C'(1+h_2^{-2})$, (1)
suffices for the error to be smaller than half that
magnitude. The positive-frequency marks and the
[density lemma](MIXED-LINEAR-TRAJECTORY.md#1-a-density-lemma-for-products-of-matrices)
now prove the improved exclusion.

In fact on **each** marked pair start where
$\eta^2 R_{1,i}\le k_0 P_{1,i}$ for a sufficiently small
fixed $k_0>0$, the distance of the linear trajectory
to the hyperplane is between two fixed positive multiples
of $P_{1,i}$. Such starts have zero upper density.
The marks have positive lower density by the summable
area bound in the linear trajectory proof. On the
remaining marks
\[
 h_1 A_1^2\le P_1\le C'\eta^2 h_1(A_1^2+A_2^2).
\]
Positive $h_1$ and sufficiently small step give the
ratio in (2). This does not prove an eventual bound on
that ratio at every time.

The term $O(\eta^2R_1)$ includes the response to gate
motion in the second row. Its second difference is not
assumed small across switches. No conclusion of nullity
throughout the region (2) follows here.

## 4. Verification

Independent AI review checked the second pairing, the
remainder variation and both alignments. Run
`python -B verify_o8_four_step_correction.py`. The replay
checks the symbolic identities, 1,512 perturbed ratio
examples and 128 signed sums. The tests use prescribed
errors and do not infer the asymptotic conclusion by timing.
