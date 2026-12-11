# O8: square-gradient reversal budgets, exclusion of short cycles, and mixed oscillatory growth

Independent AI-assisted continuation, 2026-12-11. Parent 6007ec791a539068934e4062b2395728eb363aed. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md). This supplements [SIGN-LOCK-AND-ACTIVE-RESIDUAL.md](SIGN-LOCK-AND-ACTIVE-RESIDUAL.md) and [BOUNDED-OFFSETS-AND-DIAGONAL.md](BOUNDED-OFFSETS-AND-DIAGONAL.md). We use the actual simultaneous discrete update, not gradient flow. New results: deterministic growth control of infinitely reversing output weights, a square-summability reduction that removes all sign/mask assumptions, exclusion of sufficiently frequent unbounded reversals and short periodic orbits, and a residual bound even with unbounded oscillating units when the locked subnetwork dominates training coverage and an explicit smallness condition holds. The unrestricted positive-diversity limiting probability remains open.

## 1. The square-gradient budget

Use v=(0,-1,1), B=2L+1, B0=B-1, beta_i=omega_i/(1+exp(z_i)) for signed margins z_i, g_j=sum_active beta_i y_i x_i. For any neuron suppress j and write h_k=eta g_k. Thus
 a_next=a+u.h, u_next=u+a h,
 ||g||<=B, ||g||<=B0(v.g), ||g||^2<=B^2(v.g).
These are valid at every actual iterate including gate switches. The inequalities also hold for arbitrary nonnegative residual weights of total at most one and the same signed input vectors. For I=||u||^2-a^2, the exact identity is
 I_next-I=a^2||h||^2-(a_next-a)^2.                     (1)
In particular I_next>=(1-||h||^2)I. Let delta=eta B.

**Theorem 1 (reversal budget).** Assume eta<=1/(8B^3), the sign-lock step from the previous note. If a neuron has no zero output coefficient at finite times and its output sign reverses infinitely often, then for a finite constant C0 depending on its trajectory's finite initial prefix, at every k,
 ||u_k||^2+a_k^2 <= C0 exp(Cosc sum_{l<k} ||h_l||^2),
 Cosc=3200 B^4.                                       (2)
Consequently a neuron with unbounded norm and finite cumulative square-gradient budget sum_k ||g_k||^2 must eventually have a fixed output sign.

The no-zero hypothesis is almost sure at every finite time in the original Gaussian model by the absolute-continuity lemma in ZERO-DIVERSITY-FINITE-DECISION.md. No randomness or loss descent is needed for the deterministic bound itself.

Proof. At a strict reversal index n (a_n a_(n+1)<0), |a_n|<=||h_n|| ||u_n||, so
 I_n >= (1-delta^2)||u_n||^2 >= ||u_n||^2/2.
After the first reversal I remains nonnegative by (1), since delta<1. Also ||u_(n+1)|| <=(1+delta^2)||u_n||<=2||u_n||.

We first bound a completed same-sign excursion, starting immediately after a reversal and ending at the next reversal index. Fix its sign s, put A=s a>0, b=s u, t=v.b, and M=||b_start||>0. Along the excursion t is nondecreasing and A<=||b||. If Delta=t-t_start, then
 ||b||<=M+B0 Delta,
 I <= M^2+eta B^2 [M Delta+B0 Delta^2/2].               (3)
For the second inequality use I_next-I<=eta B^2 A (t_next-t) and sum the preceding bound on A. The sum of left-endpoint t-displacements times their increments is no greater than Delta^2/2.

Suppose at any time in the excursion t>=16 B M. Since |t_start|<=2M, Delta<=9t/8, and M<=t/(16B). The first inequality in (3) gives ||b||<=B0 t+2B M<=B t. The second gives
 I/t^2 <= 1/(256B^2)+(1/(8B))[9/(128B)+81 B0/128] < 1/8.
Together with I>=0, t>0 and A>0 this places the state inside the invariant sign-lock cone of the previous note. It can never reverse afterward, a contradiction. Thus t<16 B M throughout an excursion with a future reversal. In particular
 ||u||, |a| <= 20 B^2 M <= 40 B^2 ||u_n||             (4)
where n is its immediately preceding reversal index. This bound is valid throughout every such excursion; it does not require an upper bound on the length of the excursion.

Now let n0 be the first reversal and M_k=max_{n0<=n<=k, n reversal} ||u_n||^2. Put C=1600 B^4. At every k>=n0, (4) or the current reversal bound gives a_k^2,||u_k||^2<=C M_k. At each reversal n, use (1) telescopically:
 ||u_n||^2/2 <= I_n <= I_n0 + sum_{l=n0}^{n-1} ||h_l||^2 a_l^2.
Taking the maximum over reversals no later than k yields
 M_k <= 2 I_n0 + 2 C sum_{l=n0}^{k-1} ||h_l||^2 M_l.
The elementary discrete Gronwall inequality (or induction on the product) gives
 M_k <= 2 I_n0 prod_{l=n0}^{k-1}(1+2 C ||h_l||^2)
     <= 2 I_n0 exp(2 C sum_{l=n0}^{k-1}||h_l||^2).
This and (4) prove (2), absorbing the finite prefix into C0. The finite-budget implication follows immediately. In particular the theorem does not assert the square-gradient budget is finite for every original trajectory.

## 2. Frequent reversals and short periodic orbits

**Theorem 2.** Suppose delta T<1 for some positive integer T. On any neuron trajectory with nonzero coefficients and infinitely many reversals whose successive gaps are eventually at most T, its parameters remain bounded, a_k tends to zero, I_k has a finite limit, and sum (a_next-a)^2<infinity.

Proof. Write n_i for the consecutive strict reversal indices on that tail, and Delta a_k=a_(k+1)-a_k. Then |a_(n_i+1)|<=|Delta a_(n_i)|. For k=n_i+1,...,n_(i+1),
 |a_k|<=sum_{l=n_i}^{k-1}|Delta a_l|.
By Cauchy--Schwarz and the gap bound,
 sum_{k=n_i+1}^{n_(i+1)} a_k^2 <= T^2 sum_{l=n_i}^{n_(i+1)-1}(Delta a_l)^2.
Sum these blocks up to reversal n_r. By (1),
 I_(n_r+1) <= I_(n0+1) + delta^2 T^2 (Delta a_n0)^2
  - (1-delta^2 T^2) sum_{k=n0+1}^{n_r-1}(Delta a_k)^2
  - (Delta a_n_r)^2.
Since I>=0 after the first reversal, the squared differences have finite sum. The block inequality gives sum a_k^2<infinity as well; in particular a_k->0 and sum a_k^2||h_k||^2<infinity. Identity (1) gives convergence of I, so ||u_k||^2 is bounded and convergent. This does not imply convergence of the hidden vector direction. This theorem only needs delta<1, not the stricter cone step. In particular an unbounded infinitely reversing neuron must have arbitrarily late reversal gaps greater than T for every T with delta T<1.

**Theorem 3 (no short nonconstant period).** For any width, any diversity, and any step eta>0 satisfying eta B P<1, the original deterministic map has no nonconstant periodic parameter orbit of period P. Zeros in the output coefficients are allowed in this statement.

Proof. On a periodic orbit consider any unit. If all its output coefficients have the same strict sign, v.u is monotone by v.u_next-v.u=a v.h. Periodicity forces v.h=0 at every step, hence h=0 by the separator inequality; the unit is constant. Otherwise there is a cyclic index n with a_n a_(n+1)<=0. Starting at n+1 and traversing the cycle, |a_k|<=sum_{l=0}^{P-1}|Delta a_l| for every k. Therefore sum a_k^2<=P^2 sum (Delta a_k)^2. Telescoping (1) around the period gives
 sum (Delta a_k)^2=sum a_k^2||h_k||^2
 <=(eta B P)^2 sum (Delta a_k)^2.
The strict step/period inequality forces all output differences zero. The constant output coefficient must be zero by the cyclic index condition, and then the hidden update is zero too. Every unit is constant. For example L=4 and eta=1/5832 imply no nonconstant parameter cycles of periods 1 through 647 (period 1 is tautologically constant). This does not exclude longer cycles, nonperiodic recurrent motion, or a nonconvergent probe sign along convergent parameters.

## 3. A single square-summability condition implies successful extrapolation

Let R_all(k)=sum over all original training data of beta_i(k), including uncovered data. Suppose positive diversity and the original cone step eta<=1/(8B^3).

**Corollary 4.** If sum_k R_all(k)^2<infinity, then all training margins tend to positive infinity, all unbounded neurons eventually have fixed output sign, and for every finite width and L>=5 the probe logit tends to negative infinity. These conclusions need no assumed stabilization of training masks. For width two and L=4 the previous static classification obstruction gives eventual nonpositive probe under the same condition.

Proof. R_all(k)->0 and each omega_i>0 give z_i(k)->+infinity. Also ||g_j(k)||<=B R_all(k), so Theorem 1 forces every unbounded neuron to have eventual fixed output sign, off the null finite-time zero-coefficient set. The previous eventual-entry theorem puts each such neuron into its sign-lock cone on a tail, in particular a_j(u_j.v)>=0. All other neurons are bounded and contribute a uniformly bounded difference between the probe and any fixed training input. For L>=5, x^-=(1,ceil(L/2)-1,1)=x*+v is a negatively labeled training point. Each aligned unbounded unit's contribution is nondecreasing along v. Hence f(x*)<=f(x^-)+O(1)->-infinity. The conclusion does not require a separate analysis of bounded neurons, even if they reverse signs or masks forever. The new hypothesis is square summability of the actual global residual, not a condition proved unconditionally here. Training loss tending to zero alone is not assumed to imply this summability.

## 4. Growth control even with unbounded sign-oscillating units

We extend the previous bounded-offset residual estimate. Suppose eta<=1/(8B^3). On a tail choose a fixed nonempty set U of cone-locked units containing every unbounded unit whose output sign eventually stabilizes. Every other unit is either bounded or reverses infinitely often (we work off finite-time coefficient zeros). Suppose that on this tail every datum activated by ANY unit is also activated by at least one unit in U. This is the coverage domination hypothesis, not an assertion for every original trajectory.

Define N_k=sum_{j in U}(a_j^2+||u_j||^2), R_k=sum over U-covered data of the actual beta_i(k), S_K=sum_{k<K}R_k, and let N_other be the total squared norm of the remaining units. Assume R_k<=r on the tail, for a constant 0<r<=1, and
 alpha=4 Cosc m eta B^2 r <= 1/2.                      (5)
One sufficient parameter-only condition uses r=1 and eta<=1/(8 Cosc m B^2)=1/(25600 m B^6), in addition to the cone condition. This extra sufficient step is very restrictive; for the original cone step the theorem also applies on tails with sufficiently small actual residuals, for example R_k->0.

**Theorem 5.** Under these conditions,
 max_{k<=K} N_k=O(log(K+2) log log(K+e^e)),
 S_K=O(log log(K+e^e)),
 N_other(k)=O((1+N_k)^alpha).                         (6)
The assumptions do NOT require any eventual fixed masks, and allow infinitely reversing, unbounded neurons outside U.

Proof. Reset time to the common tail. For all units, coverage domination gives ||g_j||<=B R_k. Thus
 sum_{k<K} ||h_j(k)||^2 <= eta^2 B^2 r S_K.
For every infinitely reversing unit (2) then bounds its squared norm by C_j exp(Cosc eta^2 B^2 r S_K), and the bounded units obey the same upper bound with an adjusted constant. Summing across the finite set gives this bound for N_other. The separator-growth estimate for the locked subnetwork is, independently of the other units,
 S_K <= (4/eta) sum_{j in U} log(t_j(K)/t_j(0))
     <= C log(1+N_K)+D, C=4m/eta,                     (7)
with a finite constant D (enlarge it if necessary to be nonnegative). Substitution proves the last assertion of (6). When R_k->0 the same argument on successive tails gives N_other(k)=O_alpha((1+N_k)^alpha) for every alpha>0, with constants depending on alpha.

For the locked subnetwork the exact radial identity and its quadratic correction absorption from the previous note give
 N_K <= 2 N_0+8 eta sum_{k<K, i U-covered} beta_i y_i f_U(x_i).
Writing f=f_U+f_other, we have y_i f_U(x_i)<=z_i+(B/2)N_other(k). As before beta_i z_i<=beta_i log(omega_i/beta_i), whose sum at fixed k is at most R_k log(1/R_k) by the log-sum inequality. Consequently
 N_K <= 2 N_0+8 eta [ S_K log(K/S_K) + C' sum_{k<K} R_k(1+N_k)^alpha].   (8)
Let M_K=max_{k<=K}(1+N_k). Evaluate (8) at an index realizing M_K (the initial maximum requires no estimate). Use (7) and S log(K/S)<=S log(K+2)+1 to obtain
 M_K <= A + A(1+log M_K) log(K+2) + A M_K^alpha(1+log M_K)
for a finite constant A independent of K. Because alpha<=1/2, the last term is bounded by M_K/2 plus a constant. We obtain M_K=O((1+log M_K) log(K+2)). First use 1+log M=O(sqrt(M)) for M>=1 to get M_K=O(log^2(K+2)); substitute into the same inequality to get the first bound of (6). Equation (7) gives the second. All estimates hold for the actual residual, not the residual of a separately trained subnetwork.

### Consequence for the original probe

At positive diversity and L>=5 suppose the negative anchor x^-=x*+v is U-covered on the tail. If the probe logit is positive then the diagonal inequality for U gives
 z_-(k)=-f(k,x^-) <= |f_other(k,x*)-f_other(k,x^-)|
                              <=B N_other(k).
Using (6) for k<K, such a step consumes at least
 omega_- / [1+exp(C''(log(K+2) log log(K+e^e))^alpha)]
of the residual S_K, where omega_-=epsilon/L^2. Hence the number of positive-probe steps before K is bounded by
 O(log log(K+e^e)) exp(O((log(K+2) log log(K+e^e))^alpha))
 = K^{o(1)}.                                         (9)
In particular the trajectory's average positive-probe indicator tends to zero at rate K^(-1+o(1)), even though some units may reverse their signs infinitely often and have unbounded norm. If the anchor is only intermittently U-covered, (9) counts the conjunction with anchor coverage. On a measurable initialization event satisfying these hypotheses, dominated convergence gives convergence of the restricted Cesaro average of the probability to zero. The trajectory-dependent constants in (9) have not been integrated to give a uniform probability rate. Neither (9) nor the growth theorem implies pointwise-in-k probability convergence.

## 5. Replay and precise remaining obligations

verify_o8_reversal_budget.py checks 1200 simultaneous-update identities with rational residual weights, 955 controlled switching states with 187 reversals and 183 completed-excursion inequalities, and 19277 cyclic sign-crossing Poincare instances. The controlled switches are allowed signed-gradient sequences, NOT asserted to be actual logistic GD or witnesses of infinite reversals; they check the more general deterministic inequalities. The constants for the cone and growth estimate are also checked. The mathematical proofs establish the stated universal conditional theorems, not the finite replay.

The zero-diversity finite-decision candidate remains unchanged. The new result reduces the infinite-sign obstacle to divergence of the square-gradient budget and excludes fast unbounded oscillations and short periods. The remaining task for O8 is to control the square-gradient budgets and persistent coverage of the actual positive-diversity trajectories without imposing new hypotheses, or find a counterexample to the limit; the almost-sure and fixed-time probability convergence of the original mixed-label map are still unresolved. No Lean, complete literature-priority check, or independent referee review. No other branch, published manuscript or MAIS issue modified.
