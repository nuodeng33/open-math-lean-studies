# O52. The limiting count is a mixture of dominant neurons' Fourier power spectra

For the Gaussian ReLU ensemble in [MAIS-O52](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O52.md), there is an initialization event of probability tending to one on which every Clarke trajectory has a limiting distribution of target spectral mass. It is proportional to the square of a nonnegative mixture. Its components are the output power spectra of the neurons attaining the largest individual projective rate, weighted by their *limiting relative squared neuron norms*. This gives an exact reduction of the \(p\)-normalized question for every fixed \(0<\delta<1\). The distribution of that mixture under Gaussian initialization remains unknown.

## 1. Individual rates and the amplitudes of ties

Use Euclidean parameter norms, the mean full-table loss, \(r_i=\|\theta_i\|\), \(r=\|\theta\|\), \(x_i=\theta_i/r_i\), and single-neuron centered correct-label correlation \(C\). Fix \(p,m,\lambda>\Lambda(C_p)\), with \(\Lambda\) the [exact decay threshold](EXACT-DECAY-THRESHOLD.md). Ignore any initially zero neurons. For each nonzero neuron there are a unit vector \(x_i^*\), a critical value \(s_i=C(x_i^*)\), and an amplitude \(a_i>0\) such that

\[
 x_i(t)\to x_i^*,\qquad e^{2(\lambda-s_i)t}r_i(t)\to a_i .
\]

Both convergences are exponential for each fixed trajectory and prime. All \(s_i\) belong to the same **finite** set determined by the single-neuron gate faces. This leaves room for ties of positive probability.

To prove this, use the chamber derivative decomposition from [projective convergence](../MAIS-O5/PROJECTIVE-SUPERCRITICAL.md), retaining its individual block bounds. The logit Jacobian in block \(i\) is \(O(r_i)\), and the difference of the smooth loss gradient from its value at zero logits is \(O(r^2)\). Passing through the same convex combinations of limiting chamber derivatives gives

\[
 \dot\theta_i=-2\lambda\theta_i+r_i\xi_i+e_i,\qquad
 \xi_i\in\partial C(x_i),\qquad \|e_i\|\le K r_i r^2 .
\]

The constants in this section may depend on the finite ensemble and initial norm. Each \(r_i\) stays positive by the lower Gronwall bound, and \(r(t)\le r(0)e^{-2dt}\) for \(d=\lambda-\Lambda>0\). Positive homogeneity gives \(\langle \xi_i,x_i\rangle=2C(x_i)\). With \(P_x=I-xx^\top\), the angular equation is \(\dot x_i=P_{x_i}\xi_i+\eta_i\), where \(\|\eta_i\|\le K r^2\). Along any absolutely continuous path on the sphere the chain rule gives \((C(x_i))'=\langle P_{x_i}\xi_i,\dot x_i\rangle\) almost everywhere. Indeed, on each of the finitely many gate faces the path derivative is tangent to that face almost everywhere during its visits, and all adjacent chamber gradients agree on tangents.

Here the sphere gradient has a square-root bound. Each face lies in a subspace \(L\) given by its gate ties, and on this subspace its quadratic formula is \(x^\top A x\), for a symmetric operator \(A:L\to L\). Every adjacent quadratic has the same restriction to \(L\). Thus

\[
 \|P_x\xi\|\ \ge 2\|(A-qI)x\|,\qquad q=C(x),\quad x\in L,\quad \|x\|=1,\quad \xi\in\partial C(x).
\]

For clarity, let \(s\) be any eigenvalue in the finite union of the spectra of these face matrices. Let \(h>0\) be its minimum separation from the other distinct eigenvalues, when such eigenvalues exist. In a face eigenbasis, \(|q-s|\le h^{-1}\|(A-sI)x\|^2=h^{-1}(\|(A-qI)x\|^2+(q-s)^2)\). Hence if \(|q-s|\le h/2\), then \(\|P_x\xi\|\ge c\sqrt{|q-s|}\). If all eigenvalues equal \(s\), the bound is immediate.

Here are details applying this inequality to the perturbed equation. Suppress the index, put \(z=e^{-4dt}\) and choose \(B\) with \(\|\eta\|\le Bz\). The energy \(\Phi=-C(x)+Az^2\), with \(A\) sufficiently large, satisfies \(-\Phi'\ge b(\|\dot x\|^2+z^2)\) for some \(b>0\), by the chain rule and Young's inequality. It follows that \(q=C(x(t))\) has a limit \(s\) and that along some times tending to infinity \(\|\dot x\|+z\to0\). The face estimate on a subsequence in one face implies \(s\) is an eigenvalue of that face matrix. Write \(D=\Phi+s\ge0\). On the tail the square-root bound yields \(\sqrt D\le K'(\|\dot x\|+z)\), so \(D'\le-b'D\). Dividing the dissipation inequality by \(\sqrt D\) also bounds the remaining path length by \(K''\sqrt{D(t)}\). This gives exponential convergence of \(x\) to \(x^*\), where closedness of the Clarke graph on the small-speed subsequence gives \(P_{x^*}\xi^*=0\) for some \(\xi^*\in\partial C(x^*)\). Finally

\[
 (\log r_i)'=-2\lambda+2 C(x_i)+O(r^2).
\]

The difference from \(-2\lambda+2s_i\) decays exponentially and is integrable. Exponentiation gives the asserted positive, finite amplitude even when several neurons have exactly the same rate. Also \(s_i\ge0\) almost surely under the stated Gaussian initialization: output residuals sum to zero, so the mean of the output vector \(w_i(t)\) equals \(e^{-2\lambda t}\operatorname{mean}(w_i(0))\), with nonzero initial mean almost surely.

## 2. The finite-prime count on a positive dominant rate

Let \(s=\max_i s_i>0\), \(I=\{i:s_i=s\}\), and \(\alpha_i=a_i^2/\sum_{j\in I}a_j^2\) for \(i\in I\). In the unit limiting block use probability-normalized coordinates \((U_i,V_i,W_i)=\sqrt p\,x_i^*\). Put \(H_i(a,b)=(U_i(a)+V_i(b))_+\), and

\[
 R_i(c)=p^{-1}\sum_a H_i(a,c-a)-p^{-2}\sum_{a,b} H_i(a,b).
\]

Expectations and Fourier transforms on \(C_p\) below use uniform probability. The output block of every Clarke subgradient of \(C\) is its ordinary output derivative. Projective criticality \(\xi_i^*=2s x_i^*\) therefore implies

\[
 R_i=2ps W_i,\qquad \mathbb E W_i=0,\qquad \mathbb E W_i^2=1/2 .
\]

The last identity follows from \(ps=\mathbb E R_i W_i\). Write \(n=(p-1)/2\) and \(q_i(z)=4|\widehat W_i(z)|^2\) for \(1\le z\le n\). Parseval and conjugate symmetry make this a probability vector. Define \(q=\sum_{i\in I}\alpha_i q_i\). For a vector \(q\) on the \(n\) frequency pairs let

\[
 T_\delta(q)=\min\{|S|:\ \sum_{z\in S}q(z)^2\ge (1-\delta)\sum_z q(z)^2\}.
\]

Then the asymptotic O52 relative masses, normalized to sum to one over the frequency pairs, are precisely \(q(z)^2/\sum_yq(y)^2\). In particular \(N_\delta(\theta(t))\to T_\delta(q)\) except at the finitely many possible normalized prefix-sum boundaries for that trajectory. To see this, scale the network logits by \(e^{4(\lambda-s)t}\). Only the neurons in \(I\) survive, contributing their unit-direction logits with coefficients \(a_i^2\). The unnormalized Fourier correlation of the \(i\)-th unit direction with the single target character \(e^{2\pi iz(a+b-c)/p}\) is

\[
 p^{-1}\widehat R_i(z)\overline{\widehat W_i(z)}
     =2s|\widehat W_i(z)|^2 .
\]

Centering the logits preserves the nonzero character coefficients. Each conjugate pair contributes twice the squared modulus of the displayed coefficient, divided by the common squared norm of the centered logits when computing the original \(b_z^2\). Both factors cancel upon dividing by \(\sum_y b_y^2\). The resulting relative mass uses the *square of the mixture* of power spectra, and \(\sum_z q(z)=1\) ensures positive limiting target mass in the rescaled logits.

Let \(k=T_\delta(q)\). The sorted prefix sums of the normalized pair masses are continuous in the vector of masses. The limiting prefix of length \(k-1\) lies strictly below \(1-\delta\). If the prefix of length \(k\) equals \(1-\delta\), then \(k<n\) and the prefix of length \(k+1\) lies strictly above it, since positive mass remains. Thus the count eventually equals \(k\) away from equality and eventually belongs to \(\{k,k+1\}\) at equality. For any given sequence of measurable selections, the random prefix thresholds at each prime have at most countably many atoms across all primes. Off that exceptional set, bounded convergence applies on the event \(s>0\) at each fixed prime.

## 3. Positive dominant rates with high probability in the prescribed ensemble

Fix \(C_0,\lambda_0,\tau_0>0\), \(m=\lceil C_0p\rceil\), \(\lambda=\lambda_0\), \(\tau=\tau_0/\sqrt p\). There are constants \(c,\rho>0\) such that with probability tending to one, **every** Clarke trajectory has at least \(\rho m\) neurons satisfying \(s_i\ge c/p^2\). The failure probability is \(O_A(p^{-A})\) for each fixed \(A>0\). This count is a lower bound on the number with positive rates, not on the multiplicity of the largest rate.

**Uniform softmax control.** Let \(D_0\) be the largest absolute initial coordinate and \(L_0=\|F(0)\|_\infty\) the largest absolute initial logit. With probability \(1-o(1)\),

\[
 D_0=O\big(\sqrt{\log p/p}\big),\qquad L_0=O(\log p/\sqrt p).
\]

The first estimate is a Gaussian union bound over \(3mp\) coordinates. Conditional on input tables whose maximum obeys the same bound, each initial logit is a centered Gaussian of variance at most \((\tau_0^2/p)m(2D_{\rm in})^2=O(\log p/p)\), where \(D_{\rm in}\) uses input coordinates alone. A union bound over \(p^3\) logits proves the second estimate. For any fixed \(A>0\), the implicit constants in the two thresholds can be chosen so that the probability of either failing is \(O_A(p^{-A})\).

As long as \(\|F(t)\|_\infty\le1\), softmax probabilities are at most \(e^2/p\). For each parameter coordinate \(j\), directly differentiating the mean loss gives

\[
 |\dot\theta_j+2\lambda\theta_j|\le K D(t)/p,\qquad D(t)=\|\theta(t)\|_\infty .
\]

For an input coordinate this follows by summing over only one row or column and bounding the output residual by \(2D(t)\). For an output coordinate, each gate is at most \(2D(t)\), and the correct-label indicator has full-table mean \(1/p\). These estimates persist through all Clarke combinations. Integration yields \(\|e^{2\lambda t}\theta(t)-\theta(0)\|_\infty\le D_0(e^{Kt/p}-1)\). The ReLU product estimate now gives

\[
 \|F(t)\|_\infty\le e^{-4\lambda t}
 \big[L_0+2mD_0^2(e^{2Kt/p}-1)\big]
 \le \varepsilon_p e^{-2\lambda t},\quad
 \varepsilon_p=L_0+O(mD_0^2/p)=o(1).
\]

The second inequality uses \(e^x-1\le xe^x\) and fixed \(\lambda>0\) for large \(p\). By continuity it closes the bootstrap for all time.

For each input pair the Euclidean norm of the softmax difference from uniform is at most \(K\|F(t)\|_\infty/\sqrt p\), by the preceding logit bound. Consequently the loss remainder in Section 1 satisfies the sharper bound \(\|e_i\|/r_i\le K\|F(t)\|_\infty/p\). Indeed the output block is the mean of the gate times the residual vector, and the mean absolute gate is at most \(\sqrt{2/p}\,r_i\). Each input-block coordinate is bounded by \(p^{-1}\|w_i\|K\|F(t)\|_\infty/\sqrt p\), with \(p\) coordinates per block. The angular chain rule gives \((C(x_i))'\ge-\|\eta_i\|^2/4\). Integration yields, simultaneously for all neurons and trajectory selections,

\[
 s_i\ \ge\ C(x_i(0))-O(\varepsilon_p^2/p^2).
\]

**Positive correlations at initialization.** In one initial neuron write the coordinate tables as \(\tau_0/\sqrt p\) times independent standard Gaussians \(X_a,Y_b,Z_c\). Let \(k(X,Y)=(X+Y)_+\). Subtract its conditional means in each argument and add back its overall mean to obtain \(k_0=k-\mathbb E(k\mid X)-\mathbb E(k\mid Y)+\mathbb Ek\). This degenerate kernel has positive variance \(\sigma^2\) and finite fourth moment. Positivity follows, for example, from the nonzero rectangular difference of the continuous \(k\) at \(X,Y\in\{-1,1\}\), which persists on open neighborhoods.

Put \(L_c=p^{-1}\sum_a k_0(X_a,Y_{c-a})\) and \(R_c=L_c-p^{-1}\sum_dL_d\). Subtracting the row and column terms changes no \(R_c\). Within a fixed sum class the summands are independent. Different classes have zero covariance, since distinct cells share at most one Gaussian and the kernel is conditionally centered. Hence \(\mathbb E\sum_c R_c^2=(1-1/p)\sigma^2\). The independent fourth-moment estimate \(\mathbb E L_c^4=O(p^{-2})\) gives \(\mathbb E(\sum_c R_c^2)^2\le\mathbb E(\sum_c L_c^2)^2\le p\sum_c\mathbb E L_c^4=O(1)\). By Paley–Zygmund, \(\sum_c R_c^2\) exceeds a fixed positive constant with probability bounded below uniformly in \(p\).

Conditional on \(X,Y\), the unnormalized correlation is \(\tau_0^2 p^{-2}\sum_c R_c Z_c\), a centered Gaussian. The preceding event therefore gives a uniform positive probability that this exceeds \(c_1/p^2\) for some \(c_1>0\). The squared neuron norm exceeds \(6\tau_0^2\) with probability \(o(1)\) by chi-square concentration. It follows that \(\Pr(C(x_i(0))\ge c_2/p^2)\ge\rho_0>0\) for all large \(p\). Independence of the *initializations* and a binomial lower-tail bound give at least \(\rho_0 m/2\) such neurons except with probability \(e^{-\Omega(m)}\). Intersect with the uniform softmax event and apply the integrated angular estimate to obtain the claim. No independence of the terminal directions is used.

In particular, define \(Q_p=q\) on \(s>0\) and give it any fixed probability-vector value otherwise. For every fixed \(0<\delta<1\) and every sequence of measurable trajectory selections, the quantity in O52 equals

\[
 \limsup_{p\to\infty} p^{-1}\mathbb E\,T_\delta(Q_p).
\]

Indeed, at each fixed \(p\), the preceding prefix argument and boundedness give
\[
 -n\Pr(s\le0)\ \le\
 \liminf_{t\to\infty}\mathbb E N_\delta-\mathbb E T_\delta(Q_p)
 \ \le\ \limsup_{t\to\infty}\mathbb E N_\delta-\mathbb E T_\delta(Q_p)
 \ \le\ 1+n\Pr(s\le0).
\]
The unit term may be dropped except at the countably many possible atoms for the chosen sequence of selections. The complement costs at most \(n\Pr(s\le0)=O_A(p^{1-A})\). Division by \(p\) gives the stated reduction even on a threshold boundary. Away from atoms the *unnormalized* error is smaller than every fixed inverse power asymptotically. This takes the time limits at fixed prime first.

## 4. What individual spectral concentration can establish

For any positive-rate single critical neuron, its gate satisfies

\[
 \sum_{z\ne 0}|\widehat R(z)|
 \le \sqrt{\mathbb E|U|\,\mathbb E|V|}\le\tfrac12 .
\]

Use the identity \((U+V)_+=\int_\mathbb R {\bf1}_{U>t}{\bf1}_{V>-t}\,dt\). At nonzero \(z\) the Fourier coefficient of the diagonal gate average factors under this integral. Parseval and Cauchy–Schwarz bound the sum of the absolute products by the integral of \(\sqrt{\operatorname{Var}({\bf1}_{U>t})\operatorname{Var}({\bf1}_{V>-t})}\). On the positive half-line the integral is at most \(\sqrt{\mathbb EU_+\,\mathbb EV_-}\), using the event \(U>t\) and the complementary event \(V\le-t\). On the negative half-line it is at most \(\sqrt{\mathbb EU_-\,\mathbb EV_+}\). Another Cauchy–Schwarz proves the first inequality. The second follows from \(\mathbb E(U^2+V^2)=1/2\).

In particular \(\sum_{z=1}^n\sqrt{q_i(z)}=\sum_{z\ne0}|\widehat W_i(z)|\le(4ps)^{-1}\). Put \(B=(4ps)^{-1}\sum_{i\in I}\sqrt{\alpha_i}\). For the mixture, \(\sum_z\sqrt{q(z)}\le B\). Hölder gives \(\sum q^2\ge B^{-2}\), and the \(j\)-th largest \(q\) is at most \((B/j)^2\). Summing the squared tail yields

\[
 T_\delta(q)\le \min\left\{n,\ \left\lceil\frac{(\sum_{i\in I}\sqrt{\alpha_i})^2}
 {(4ps)^2(3\delta)^{1/3}}\right\rceil\right\}.
\]

Every single-neuron *global* maximizer thus has \(O_\delta(1)\) count uniformly in the odd prime, by the [lower bound on \(p\Lambda(C_p)\)](EXACT-DECAY-THRESHOLD.md). Yet even full-network global maximality permits large counts. Take a maximizing neuron with pair spectrum \(q_0\). The scalar group \(\mathbb F_p^\times/\{\pm1\}\) acts freely and transitively on the \(n\) pairs. Use \(k=\min(m,n)\) distinct multiplicative images of that neuron, with equal norms, padding with zero neurons as needed and normalizing the whole network. This is again a global maximizer by additivity. The mixture of these templates has \(\|q\|_\infty\le1/k\), because the sum over the *full* orbit of the translated template values at any fixed frequency is one. Since \(\sum q^2\ge1/n\), its count is at least \((1-\delta)k^2/n=\Omega_{C_0,\delta}(p)\). Using identical copies yields \(O_\delta(1)\) at the same width.

**Positive Gaussian probability at each fixed prime.** In fact both bounds persist, with slack in their constants, on open sets for the full training dynamics. Here is the stability argument needed to pass from chosen maximizers to open sets. Fix any unit full-network global maximizer \(x^\dagger\), and write \(C_m(x)=\sum_i C(x_i^{\rm block})\) on the unit total-parameter sphere (the blocks here are not individually normalized). Section 1's face matrices, gradient bound, angular chain rule and remainder bound apply to \(C_m\) by the same proof. The bound on the remainder is uniform for initial radii \(r_0\le1\). Use \(z=r_0^2e^{-4dt}\) so that \(\|\eta\|\le Kz\) with fixed \(K\), and \(D=\Lambda-C_m(x)+Az^2\). Then \(-D'\ge b(\|\dot x\|^2+z^2)\). The square-root estimate at \(\Lambda\) holds whenever \(D(0)\) is sufficiently small, because \(0\le\Lambda-C_m(x(t))\le D(t)\le D(0)\). As in Section 1, integration of \(-(\sqrt D)'\) bounds the *entire* angular length by \(K'\sqrt{D(0)}\). Taking the initial direction near \(x^\dagger\) and \(r_0>0\) sufficiently small therefore keeps every trajectory in any prescribed neighborhood of \(x^\dagger\).

The relative target masses depend continuously on the full-network direction in a neighborhood of either constructed maximizer, since its total target mass is nonzero. At the sparse maximizer take a set of \(O_\delta(1)\) frequencies capturing \(1-\delta/2\) of the mass. In a neighborhood it still captures more than \(1-\delta\). At the dense maximizer every individual relative mass is at most \(n/k^2\), hence at most \(2n/k^2\) in a neighborhood. The stability estimate gives open sets of initial parameters on which, respectively, \(N_\delta(\theta(t))=O_\delta(1)\) and \(N_\delta(\theta(t))\ge(1-\delta)k^2/(2n)\) for **all finite times and all selections**. Nondegenerate Gaussian initialization assigns positive probability to each such open set at each sufficiently large prime. This argument gives no nonvanishing lower bound for either probability as \(p\) grows.

The outstanding estimate is how the Gaussian flow distributes \(Q_p\). The positive-rate bound \(s\gtrsim p^{-2}\) does not give \(ps\gtrsim1\), and the preceding count of positive-rate neurons does not count exact ties at the maximum. Even for \(ps\gtrsim1\), one needs control of the tied amplitudes and their frequency locations. For instance, \(ps\) bounded away from zero and \((\sum_{i\in I}\sqrt{\alpha_i})^2=o(p)\) with high probability would imply a zero normalized count. A nonvanishing probability of \(\|Q_p\|_\infty=O(1/p)\) would imply a positive normalized count. Neither behavior follows from the known collapse, individual stationarity, or transitivity on frequency pairs.
