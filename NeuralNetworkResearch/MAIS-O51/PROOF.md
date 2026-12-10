# O51 — local stability surface and a global pure-storage bound

Source: [MAIS-O51, Example 6.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) (source blob f4ae1d1e40ef459da15b2eebf5e46acb2e687cc3). AI-assisted candidate proof, 2026-12-10.

Set q=1-S, mu=q/2, v=q(1+3S)/12. The objective is L_1+I L_2+2 lambda w_1^2 w_2^2. Take the pure storage point theta_0=(1,0,0,mu) in coordinates (w_1,w_2,b_1,b_2); its loss is I v. We determine its exact second-order stability threshold (except for the equality surface). This is not yet the full global phase diagram.

## 1. Directional quadratic expansion

Let theta=theta_0+(s,t,r,c), and let d be the Euclidean norm of this increment. Near theta_0, the second output is strictly positive everywhere on the compact input cube, so its exact squared loss is
$$v[(1-t^2)^2+((1+s)t)^2]+[\mu(1-t^2-(1+s)t)-\mu-c]^2.$$
The first preactivation equals X+2sX+tY+r+O(d^2) uniformly. The first loss has the uniform second-order expansion
$$E[(2sX+tY+r)^2 1_{X>0}+(tY+r)_+^2 1_{X=0}]+o(d^2).$$
To justify uniformity, replace the preactivation by its first-order approximation using ReLU Lipschitzness (error in squared loss O(d^3)). On the X>0 continuous component, the approximation fails to be linear only where X<=C d, a set of probability O(d), with squared error O(d^2); the atom X=0 is treated exactly. Thus the objective increment is
$$Q(s,t,r,c)+o(d^2)$$
with
$$Q=E[(2sX+tY+r)^2 1_{X>0}+(tY+r)_+^2 1_{X=0}]+(2\lambda-Iv)t^2+I(c+\mu t)^2.$$

## 2. Optimize both signs of the cross weight

If t>0, set r=-t z and minimize over s,c. Completing the square using E[U]=1/2,E[U^2]=1/3 for U uniform on [0,1] yields
$$H_+(z)=qv+q(z-\mu)^2/4+S E[(Y-z)_+^2].$$
The last term is convex in z. On [0,1] it is Sq(1-z)^3/3. The unique minimizer over all real z is z=1/2 (strict convexity, vanishing derivative there). Hence
$$H_+(S)=q(4+10S-9S^2)/48.$$
If t<0 put r=|t|z. The analogous expression is
$$H_-(z)=qv+q(z-\mu)^2/4+S E[(z-Y)_+^2].$$
On [0,1] the last term is S^2 z^2+Sq z^3/3. The unique minimizer z_* lies between 0 and mu because the derivative is negative at 0 and positive at mu, and obeys
$$Sq z_*^2+(q/2+2S^2)z_*-q^2/4=0.$$
Write H_-(S)=H_-(z_*). Define
$$\lambda_{\rm loc}(I,S)=\tfrac12[Iv-\min(H_+(S),H_-(S))].$$

For lambda below this number there is a direction with Q<0, hence the pure point is not a local minimum. For lambda strictly above it, Q is strictly positive on all nonzero directions: for t!=0 use the optimized coefficients, while t=0 gives the positive quadratic norm on the remaining variables (q>0, I>0). Continuity and compactness of the unit sphere give a positive minimum of Q there. The uniform expansion proves strict local minimality. The [critical-surface extension](LOCAL-BOUNDARY.md) treats equality by profiling the terms of orders three through five. The other pure storage point is obtained by swapping feature labels and scaling the objective by I, giving threshold I lambda_loc(1/I,S).

At I=1,S=1/2 the minimizing branch is negative and
$$\lambda_{\rm loc}=(80\sqrt{10}-235)/768\simeq 0.0234143396.$$
The positive-branch coefficient also gives O49's perturbative counterexample without any regularization.

## 3. A global upper bound for the disappearance of mixed optima

Let a=w_1^2,b=w_2^2, B=min(1,I)v. For any biases the ith output, as a function of its own input with the other input fixed, has Lipschitz constant a (first feature) or b (second feature). Independence and the identity
Cov(X,g(X))=E[(X-X')(g(X)-g(X'))]/2
for an independent copy X' give Cov(X_i,g_i)<=w_i^2 v after conditioning on the other input. Expanding about mu and dropping a nonnegative square yields
$$L_1\ge v(1-2a),\quad L_2\ge v(1-2b).$$
Of course both losses are also nonnegative.

Suppose a mixed network has objective < B. Since its penalty is nonnegative, the above lower bounds imply
$$a+I b>\max(1,I)/2\ge1/2,\quad \max(a,b)>1/[2(1+I)].$$
If a>=b then the objective is at least Iv+2b(lambda a-Iv). If b>=a it is at least v+2a(lambda b-v). Consequently, for
$$\lambda\ge 2(1+I)\max(1,I)v$$
no mixed network can beat B. The best pure network attains B, so the global optimum is exactly B in this region. With strict inequality in this bound, no mixed network can tie B either: assuming objective<=B gives the corresponding weak lower bound on max(a,b), and lambda a>Iv or lambda b>v. Thus all minimizers are pure (up to the sign and bias symmetries of the pure parameterization).

One can define the global threshold as the supremum over a,b>0 of (B-L)/(2ab), clipped below at zero. This identifies the threshold variationally, bounds it above as above, and bounds it below by any positive local threshold at a best pure point. It does **not** evaluate the global threshold or decide the nature of the transition.

## Audit scope

The exact coefficients, stationary equations and special constant were checked by SymPy. The uniform directional expansion and global covariance estimate are classical proofs. The prior exploratory numerical/bias examples are not relied upon. No end-to-end Lean proof or MAIS acceptance yet.
