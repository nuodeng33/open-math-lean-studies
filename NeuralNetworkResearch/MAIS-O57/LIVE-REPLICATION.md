# Full-width local attraction of the four coset predictors

Each of the four predictors in [the coset construction](TASK-IMPROVING-SELECTION.md) has a width-128 realization in which every neuron has a strictly positive active rectangle. **A whole Euclidean neighborhood of that realization converges to the same predictor under every complete Clarke trajectory.** The limiting parameters may depend on the initialization and the trajectory. The two perfect classifiers retain their margins and key sets at their common decay, and each new attraction neighborhood has positive Gaussian mass.

This construction changes the parameter realization. In the realization with unused slots fixed at zero the endpoint is a saddle, as shown in [the independent review](TASK-SELECTION-REVIEW.md). In the present realization, the endpoint belongs to a smooth manifold of full-space local minima. Its only nearby degrees of freedom are positive divisions of the prescribed boost among copies of each detector. Individual parameter points on the manifold are stationary and distinct.

## 1. Positive splitting and the face of tied gates

Index the original live cells by \(j\), with input rectangle \(A_j\times B_j\), centered output direction \(h_j=\mathbf1_{D_j}-q_j\), and boost \(k_j>0\). Choose integers \(m_j\ge1\) with \(\sum_j m_j=128\). For example all surplus slots can copy one cell. Choose \(k_{j\nu}>0\) with \(\sum_{\nu=1}^{m_j}k_{j\nu}=k_j\), and use the original balanced parameters for a detector of boost \(k_{j\nu}\). Each copy has the same strict/tied gate pattern as its original. The scores and softmax distribution are unchanged, as is the total penalty, since the minimum squared-parameter cost of the effective vector \(z_{j\nu}=k_{j\nu}h_j\) is \(\sqrt{2g}\|z_{j\nu}\|\). Denote this parameter point by \(p_*\) and its energy by \(E_*\).

Let \(T\) be the linear subspace on which every mixed input has preactivation zero in its own copy. Strictly positive and negative gates keep their signs in a ball about \(p_*\). On \(T\) each copy has effective output \(z=tw\), \(t=x_1+x_2>0\) and input difference \(d=x_1-x_2\), where \(x_1,x_2\) are the two active block values in the two inputs. In independent smooth coordinates \((z,r,d)\) for each copy let
\[
 r=\sqrt{g/2}\,t-\|z\|/t .
\]
These are local coordinates since \(z\ne0\) and \(\partial_t r>0\). Completing a square gives the exact face objective
\[
 E|_T=J(z)+\lambda\sum_{j,\nu}(r_{j\nu}^2+g d_{j\nu}^2/2),\qquad
 J(z)=\mathrm{CE}(z)+\lambda\sqrt{2g}\sum_{j,\nu}\|z_{j\nu}\|.
\]
For each input the network adds the effective output vectors of all copies of its active cells. Thus CE is convex in the entire collection of arbitrary output vectors. At the chosen split the CE derivative for a copy equals its original cell's derivative, since the input mask and softmax law agree. The norm gradient is unchanged under positive scaling, so the original balance equations give \(\nabla J(z_*)=0\).

The full equality case is explicit. If \(z'\) also minimizes \(J\), equality at its midpoint with \(z_*\) must hold both in each copy norm and in the log-sum-exp at every input. Hence \(z'_{j\nu}=a_{j\nu}h_j\) for \(a_{j\nu}\ge0\). Its total score at each input can differ from the candidate only by a constant in the output coordinate. All these vectors are centered, so the constant is zero. For a fixed input, the directions for the distinct active original cells translate to the independent centered subgroup indicators of that circuit. Consequently \(\sum_\nu a_{j\nu}=k_j\) for each active cell, hence for all cells. Conversely all such divisions minimize \(J\). On \(T\), the local minimum manifold is their balanced lift \(r=d=0\). A small enough ball keeps every division strictly positive. Its local dimension is \(\sum_j(m_j-1)\).

## 2. Full-space control transverse to this manifold

First consider perturbations leaving \(T\). Each tied gate \(l_m\) has positive sensitivity \(D_m\) at \(p_*\). For each copy the same fractional slopes \(0<\alpha_m<1\) as in the original cell cancel the input-gradient residual, because its input and output parameters have scaled by the same positive factor. Output balance follows from \(\nabla J(z_*)=0\) and balancing of the lift. The gradient at \(p_*\) of any smooth branch with tie choices \(\sigma_m\in\{0,1\}\) is therefore \(\sum_mD_m(\sigma_m-\alpha_m)\nabla l_m\).

For any point \(p\) near \(p_*\) put \(n=p-\operatorname{proj}_T p\). A branch incident to \(p\) must agree with the sign of \(l_m(p)\) whenever it is nonzero. Thus each branch satisfies
\[
 \langle \nabla E_{\rm branch}(p),n\rangle
 \ge c\sum_m |l_m(p)|-o(1)\|n\|
 \ge (c'-o(1))\|n\|
\]
with \(c,c'>0\). The first inequality uses finitely many smooth branches, \(l_m(p)=l_m(n)\), and positivity of the minimum of \(D_m\min(\alpha_m,1-\alpha_m)\). The second uses injectivity on \(T^\perp\). The inequality passes to the Clarke convex hull regardless of correlations among binary tie signs. After shrinking the ball, integration along the normal segment gives \(E(p)\ge E(\operatorname{proj}_T p)+c'\|n\|/2\). For \(n\ne0\), every Clarke subgradient has norm at least \(c'/2\).

For directions inside \(T\), there is a direct curvature check. In the \((z,r,d)\) coordinates let \(K\) be the linear space of perturbations \(\delta r=\delta d=0\), \(\delta z_{j\nu}=a_{j\nu}h_j\) with \(\sum_\nu a_{j\nu}=0\) for each \(j\). The smooth Hessian of \(E|_T\) at the candidate is positive semidefinite and has kernel exactly \(K\). In fact:

* The \(r,d\) terms have positive Hessian on all their coordinates.
* The norm Hessian gives \(\lambda\sqrt{2g}\sum\|(\delta z_{j\nu})_\perp\|^2/\|z_{j\nu}\|\), with each orthogonal component taken relative to its cell output direction.
* The CE Hessian is the average over inputs of the softmax variance of the sum of the active output perturbations. Once the norm Hessian vanishes all these perturbations are centered, and zero variance, by softmax full support, forces their sum to vanish. Independence for each input gives zero total scalar change per original cell as above. Conversely every vector in \(K\) leaves the face cost flat locally.

The local minimum manifold in these coordinates is an open subset of the affine space \((z_*,0,0)+K\). Continuity gives a uniform positive lower Hessian bound on \(K^\perp\) throughout a small coordinate ball. For a point \(y\) there, project to that affine space and let \(v\) be the displacement. The projection still has positive splits. Integrating along \(v\) from the projection, whose gradient vanishes, gives \(\langle\nabla E|_T(y),v\rangle\ge c_1\|v\|^2\) and \(0\le E(y)-E_*\le c_2\|v\|^2\) by the local Hessian upper bound. The smooth coordinate change has bounded derivative and inverse derivative in a smaller ball. Thus the Euclidean tangential gradient in the original parameters has norm at least \(a_1\sqrt{E-E_*}\) there. At a point of \(T\) every Clarke subgradient has that same tangential projection.

Together the two estimates prove that the nearby minima are precisely the balanced positive splits described above. Shrink the Euclidean ball so that \(0\le E-E_*\le1\). The on-face square-root bound and the off-face constant bound give the elementary local Kurdyka–Łojasiewicz inequality
\[
 \|v\|\ge a\sqrt{E(p)-E_*}
 \quad\text{for every }v\in\partial_C E(p)
\]
for a common \(a>0\). No global KL hypothesis is needed here.

## 3. Trapping all Clarke trajectories

Choose a closed ball \(B_R(p_*)\) inside the neighborhood of these estimates. For any complete Clarke trajectory, the energy identity \(E'=-\|\dot p\|^2\) holds almost everywhere, since the derivative of any tied preactivation vanishes almost everywhere on its zero set. Write \(e=E-E_*\). Up to first exit from \(B_R\), whenever \(e>0\), the local inequality gives
\[
 -\frac{d}{dt}\sqrt e
 =\frac{\|\dot p\|^2}{2\sqrt e}
 \ge \frac a2\|\dot p\|.
\]
If the energy reaches \(E_*\), the trajectory stays constant while in the ball by energy descent and the local lower bound. Continuity of \(E\) permits a smaller open ball of starting points with distance below \(R/2\) from \(p_*\) and \(2\sqrt{e(0)}/a<R/2\). Their path lengths up to any putative first exit are strictly less than \(R/2\), ruling out exit. Each trajectory has finite total length and converges in the ball. Moreover \(e'\le-a^2e\) while \(e>0\), so its limit has energy \(E_*\). Its parameters therefore form a positive balanced split, and its predictor equals the prescribed one on every table entry. All 128 cells remain in their respective local neighborhoods throughout. Positive Gaussian mass and the selection-law consequences now follow from the open ball itself.

The originator of the coset construction separately challenged the full equality case, the dependence of tied gates across copies, and neighborhood trapping with a nonisolated parameter minimum. The estimates above give the details for each of those issues.
