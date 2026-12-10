# A learning coefficient at most $205/4$ at width nine

At $p=5$, there is an exact fit $w$ of width nine with $\|w\|<R_5$, active mixed-frequency units, and
$$
\lambda_{\min}(5,9;R_5)\ \le\ \lambda(w)\ \le\ \frac{205}{4}.
$$
The first eight units come from the [exact width-eight certificate of Owen](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666). A six-parameter family of exact fits through that point, together with sixteen shift and scale parameters, proves that the width-eight zero set is locally smooth and that its local learning coefficient is 49. This establishes the upper-bound half of the proposed separation in [MAIS issue #21](https://github.com/Math-for-AI-Safety/MAIS/issues/21).

## The exact point

Use zero-based column indices for the tables $x_j,y_j$ and output vectors $V_j$. Each column gives $V_j(x_j(a)+y_j(b))^2$. The [exact verifier](verify_width_nine_upper_bound.py) checks the 125 equations over $\mathbb Q(\sqrt5)$. It forms the full $125\times120$ residual Jacobian there and computes its rank as 98. In the row indexed by $(c,a,b)$, with $h_j=x_j(a)+y_j(b)$, the $x_j(a)$ and $y_j(b)$ entries are both $2V_j(c)h_j$, the $V_j(c)$ entry is $h_j^2$, and the other entries in that unit are zero.

For each unit, the shift $x_j\mapsto x_j+\sigma_j,\ y_j\mapsto y_j-\sigma_j$ with $\sigma_j=(\overline y_j-\overline x_j)/2$, where bars here denote table averages, first makes the means equal. Next multiply the two tables by the corresponding scale in
$$
\left(\frac12,\frac32,\frac32,1,1,\frac54,\frac54,\frac14\right)
$$
and divide the readout by its square. These transformations preserve the fit and are invertible. The new parameter has squared norm
$$
\frac{352857419}{202500}-\frac{122866489}{162000}\sqrt5<47
$$
by the rational estimate $\sqrt5>559/250$. The reference Fourier model in [MAIS-A6, Lemma 4.2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex) has eight sine or cosine lookup pairs, each with squared input norm 5 by Fourier orthogonality. Thus $R_5\ge1+\sqrt{40}>7$. Padding the rescaled parameter by a zero unit leaves the norm unchanged.

## Construction of the width-eight family

Use $\zeta=e^{2\pi i/5}$ and Fourier coefficients $\widehat x(k)=5^{-1}\sum_a x(a)\zeta^{-ka}$. A real table has conjugate coefficients at opposite frequencies. We specify its two nonzero frequency representatives $k=1,2$, using a bar from here on for complex conjugation. The total DC offset of a unit is $d=\widehat x(0)+\widehat y(0)$. It suffices to prescribe $d$, because the two separate means are determined up to the shift symmetry. Keep the constant-square unit at index 5 with its original score $h_5(a,b)\in\{-1,1\}$, for the moment without varying its scale or shift.

For $k=1,2$, choose complex nonzero parameters $\alpha_k,\beta_k$. Subscripts $2k$ are taken modulo 5, with $\alpha_{-1}=\overline{\alpha_1}$ and $\beta_{-1}=\overline{\beta_1}$. Write
$$
A_k=\frac{\alpha_k^2}{\alpha_{2k}},\qquad P_k=\frac{\beta_k^2}{\beta_{2k}}.
$$
We impose $P_k+\overline{A_k}=-2m_k$, where $m_1,m_2$ are real and nonzero. Take three distinct nonzero real nodes $t_1,t_2,t_3$ with elementary symmetric values $e_1=t_1+t_2+t_3,\ e_3=t_1t_2t_3=m_1/m_2$. The three mixed units, in the order $2,3,7$, have coefficients and offset
$$
\left(\widehat x_j(1),\widehat x_j(2)\right)=(\alpha_1,t_j\alpha_2),\quad
\left(\widehat y_j(1),\widehat y_j(2)\right)=(\beta_1,t_j\beta_2),\quad
d_j=m_2(t_j^2-e_1t_j),
$$
where in this display $j$ indexes the three nodes.

For each $k$, the remaining two units in that orbit have coefficients
$$
\widehat x_{k,\pm}(k)=\alpha_ke^{i\theta_{k,\pm}},
\qquad
\widehat y_{k,\pm}(k)=\beta_k B_{k,\pm}e^{i\theta_{k,\pm}},
$$
with zero total DC offset, no other frequency orbit, and nonzero real $B_{k,\pm}$. Set $U_k=1+2m_k/A_k$. The relation on $A_k,P_k$ gives
$$
(1+2m_k/P_k)\overline{U_k}
=\frac{(P_k+2m_k)(\overline{A_k}+2m_k)}{P_k\overline{A_k}}=1.
$$
Thus $U_k\ne0$. Choose $B_{k,+}=1/|U_k|$, $B_{k,-}=-B_{k,+}$, and choose local square-root branches so that $e^{2i\theta_{k,\pm}}=B_{k,\pm}U_k$. This gives both identities
$$
\frac{e^{2i\theta_{k,\pm}}}{B_{k,\pm}}=1+\frac{2m_k}{A_k},
\qquad
 B_{k,\pm}e^{2i\theta_{k,\pm}}=1+\frac{2m_k}{P_k}.
\tag{1}
$$

## Output vectors and cancellation

For a fixed $k$, let $Q_{k,\pm}=B_{k,\pm}V_{k,\pm}$. Solve the complex equation below for the two real output vectors $Q_{k,+},Q_{k,-}$, coordinatewise in $c$, and set $W_k=-Q_{k,+}-Q_{k,-}$:
$$
(e^{2i\theta_{k,+}}-1)Q_{k,+}+(e^{2i\theta_{k,-}}-1)Q_{k,-}
=\left(\frac{\zeta^{-kc}}{10\alpha_k\beta_k}\right)_{c=0}^4.
\tag{2}
$$
The two coefficients on the left are real-linearly independent at the exact point by the verifier and hence remain independent locally. Choose the readouts of the three mixed units by the invertible Vandermonde system
$$
\sum_j V_j=W_1,\qquad \sum_j t_j V_j=0,\qquad \sum_j t_j^2V_j=W_2.
\tag{3}
$$
For the coefficient at input frequencies $(k,k)$, divide by $2\alpha_k\beta_k$ and use (2). At $(k,-k)$, divide by $2\alpha_k\overline{\beta_k}$ and use $Q_{k,+}+Q_{k,-}+W_k=0$. At different nonzero frequency orbits, only mixed units contribute and their coefficient is a multiple of $\sum_j t_jV_j=0$. Conjugation takes care of the opposite signs. These coefficients are therefore exactly those of the target.

For the Fourier coefficients with one input frequency zero, consider the $x$ table first. Its centered square contributes in orbit $2k$ the vector
$$
\alpha_k^2\left(W_k+\sum_{\pm}Q_{k,\pm}
                         \frac{e^{2i\theta_{k,\pm}}}{B_{k,\pm}}\right)
=-2m_k\alpha_{2k}W_k
$$
by (1). Products between the two centered orbits in the squared $x$ tables vanish by the middle equation of (3). The same argument for the $y$ table, using the second identity of (1), gives $-2m_k\beta_{2k}W_k$ at frequency $2k$.

The mixed offsets $d_j$ supply the terms $2d_j\,x_j^{\mathrm{centered}}$ and $2d_j\,y_j^{\mathrm{centered}}$ on the respective axes. Their required moments follow by inserting the node equation $t_j^3-e_1 t_j^2+e_2 t_j-e_3=0$ into (3):
$$
\sum_j d_j V_j=m_2 W_2,\qquad
\sum_j t_j d_j V_j=m_2 e_3 W_1=m_1 W_1 .
$$
Thus for the $x$ table, the first moment contributes $2m_2\alpha_1W_2$ at frequency 1 and the second $2m_1\alpha_2W_1$ at frequency 2. The former cancels the conjugate of the squared term at $2\cdot2=-1\bmod5$, since $W_2$ is real. The latter cancels the squared term at $2\cdot1=2\bmod5$. The $y$ axis cancels in the same way. The constant-square unit changes only the $(0,0)$ Fourier coefficient and sets it to the target $1/5$ in each output. This verifies the complete fit for the family.

## Six parameters and the local zero set

Fix the magnitudes of $\alpha_1,\alpha_2$ at their reference values. Vary their two arguments and the two real parts of $P_k$ independently, setting $\Im P_k=\Im A_k$ and $m_k=-(\Re P_k+\Re A_k)/2$. The nonzero complex pair $\beta_1,\beta_2$ is recovered as a smooth local function of $P_1,P_2$. In log magnitudes the map $(\beta_1,\beta_2)\mapsto(P_1,P_2)$ has the matrix $\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)$, of determinant 3. In local arguments it has the matrix $\left(\begin{smallmatrix}2&-1\\1&2\end{smallmatrix}\right)$, of determinant 5. Two independent node parameters $t_1,t_2$ set $t_3=m_1/(m_2t_1t_2)$. All nonvanishing and distinctness conditions persist near the reference.

For the reference, the verifier extracts $t$ directly from the upstream certificate and sets $\alpha_1=\widehat x_2(1)$, $\alpha_2=\widehat x_2(2)/t_1$, with the analogous choices for $\beta_1,\beta_2$. It checks that the three mixed columns normalize to the displayed form, that the pure pairs $(4,6)$ and $(0,1)$ have the stated phases and ratios, and that the constant-square unit has squared score 1. These checks take place in $\mathbb Q(\zeta)$ with $\sqrt5=1+2(\zeta+\zeta^{-1})$. The mixed units are active because each has nonzero input amplitudes and a nonzero readout. The argument above forces unique output vectors for these normalized inputs via (2), (3) and the constant term, so the original point is on the family after the unit gauges are restored.

Each of the eight units has a scale and a shift that preserve the fit. Take the two means equal in the constructed family before applying these gauges. The sixteen gauge parameters and the six parameters above give an embedded 22-dimensional manifold near the reference. A smooth inverse to its parametrization on the image can be recovered from the lookup tables. The ratios of the two $x$-amplitudes of mixed units 2 and 3 determine $t_1,t_2$, with signs fixed on the local chart. For unit 2, the magnitudes of $\alpha_1,\alpha_2$ and the chosen sign of its scale recover the scale and phases, and its $y$-coefficients then recover $\beta_1,\beta_2$. Any specified nonzero harmonic recovers the scale of each other nonconstant unit once the six parameters are known. The signed score at a fixed input recovers the scale of the constant-square unit. The differences of the two table means recover the shifts. These recovery maps are smooth nearby. The same manifold exists through the fit with the norm adjustment above, since such a fixed gauge change is a diffeomorphism preserving all residuals.

The 98 independent residual components in the exact Jacobian cut out a smooth 22-dimensional submanifold locally by the implicit function theorem. The constructed exact family embeds into it with the same dimension, so the inverse function theorem makes the image a relative neighborhood of the reference. The full zero set therefore coincides with this submanifold locally. In the local chart with the 98 selected residuals as normal coordinates $n$, the total loss is bounded below by $\|n\|^2/50$ and above by $C\|n\|^2$ on a compact subchart. The upper bound follows from the smooth residual map and its vanishing at $n=0$. As the chart volume density is bounded above and below, the local width-eight loss has sublevel volume comparable to $\varepsilon^{98/2}$.

## Volume at width nine

Use the padded parameter $w$ with the entire ninth unit zero. For the ninth pair of lookup tables decompose $\mathbb R^{10}$ orthogonally into the shift line $(s\mathbf 1,-s\mathbf 1)$ and its nine-dimensional complement with coordinate $z$. The new unit's residual vector has norm at most $C_1\|V_9\|\|z\|^2$. Inside any sufficiently small ball about $w$, choose a product of compact coordinate boxes as follows. Give the 22 tangent coordinates, the ninth unit's shift, and its five readout coordinates fixed small boxes. Bound each active normal coordinate by $b\varepsilon^{1/2}$ and each $z$-coordinate by $b\varepsilon^{1/4}$. The sum of the two residual contributions has norm $O(\varepsilon^{1/2})$ and, by taking the constant $b>0$ small enough, the loss on the whole product is at most $\varepsilon$. Its Euclidean volume is bounded below by $c\varepsilon^{49+9/4}$ with $c>0$ depending on the ball. The volume definition of $\lambda$ in [MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) gives the asserted upper bound.

## Replay

Extract `certificates/p05_H08_qsqrt5_best.json` from the [O62 follow-up v2 archive](https://github.com/user-attachments/files/33693950/mais-o62-followup-v2.zip). The file SHA-256 is `f2ff759c564e7d2a7e398eda63266b40b04874a40aaae207522424a415dd64d4`. From the repository root, run the following with SymPy installed.

```text
python -B NeuralNetworkResearch/MAIS-O6/verify_width_nine_upper_bound.py path/to/p05_H08_qsqrt5_best.json
```
