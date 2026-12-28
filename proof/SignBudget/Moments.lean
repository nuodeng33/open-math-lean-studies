module

public import SignBudget.Model
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Positive finite moments on a symmetric two-interval set

A root-of-unity grid of size `4pn+1` is used with multiplicities.
No signed weights or endpoint attainment assumptions are required.
-/

set_option autoImplicit false
open Set Polynomial Finset
open scoped Polynomial
noncomputable section
namespace SignBudget.Pencil

def count (n p : ℕ) : ℕ := 4*p*n+1

def phase (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem phase_primitive {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (phase N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem phase_norm (N : ℕ) : ‖phase N‖ = 1 := by
  rw [phase, show (2 * Real.pi * Complex.I / (N:ℂ)) =
    ((2*Real.pi/N:ℝ):ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_nonzero (N : ℕ) : phase N ≠ 0 := by simp [phase]

theorem phase_sum {N k j : ℕ} (hN : 0 < N) (hk : k < N) (hj : j < N) :
    (∑ i ∈ range N, (phase N^i)^k / (phase N^i)^j) =
      if k=j then (N:ℂ) else 0 := by
  have hp := phase_primitive hN
  by_cases he : k = j
  · subst k
    simp [div_self,phase_nonzero]
  rw [ite_eq_right he]
  let v := phase N^k / phase N^j
  have hv : v ≠ 1 := by
    intro hv
    exact he (hp.pow_inj hk hj ((div_eq_one_iff_eq
      (pow_ne_zero _ (phase_nonzero N))).mp hv))
  have hpow : v^N = 1 := by
    unfold v
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k,
      mul_comm j, pow_mul, pow_mul, hp.pow_eq_one]
    simp
  have hsum : (∑ i ∈ range N, v^i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hv)
    rw [geom_sum_mul,hpow,sub_self]
  rw [← hsum]
  apply sum_congr rfl
  intro i _
  simp only [v, div_pow, ←pow_mul, mul_comm i]

theorem coefficient_average {N j : ℕ} {Q : ℂ[X]}
    (hQ : Q.natDegree < N) (hj : j < N) :
    (∑ i ∈ range N, Q.eval (phase N^i) / (phase N^i)^j) =
      (N:ℂ)*Q.coeff j := by
  have hN : 0 < N := by omega
  simp_rw [eval_eq_sum_range' hQ, Finset.sum_div, mul_div_assoc]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range N, Q.coeff k *
        (if k=j then (N:ℂ) else 0) := by
      apply sum_congr rfl
      intro k hk
      rw [← mul_sum, phase_sum hN (mem_range.mp hk) hj]
    _ = _ := by simp [hj,mul_comm]

theorem grid_le {N : ℕ} {Q : ℂ[X]} {z : ℂ}
    (hQ : Q.natDegree < N) (hz : ‖z‖ = 1) :
    ‖Q.eval z‖ ≤ ∑ i ∈ range N, ‖Q.eval (phase N^i)‖ := by
  let A := ∑ i ∈ range N, ‖Q.eval (phase N^i)‖
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h : ∀ j ∈ range N, ‖Q.coeff j * z^j‖ ≤ A/N := by
    intro j hj
    rw [norm_mul,norm_pow,hz,one_pow,mul_one,le_div_iff₀ hN,mul_comm]
    have hc := congrArg norm (coefficient_average hQ (mem_range.mp hj))
    rw [← show ‖(N:ℂ)*Q.coeff j‖ = (N:ℝ)*‖Q.coeff j‖ by simp, ← hc]
    unfold A
    apply norm_sum_le_of_le
    intro i _
    simp [norm_pow,phase_norm]
  rw [eval_eq_sum_range' hQ]
  have hb : ‖∑ j ∈ range N, Q.coeff j * z^j‖ ≤ ∑ _j ∈ range N, A/N :=
    norm_sum_le_of_le _ h
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne'] at hb
  exact hb

/-- Affine map from a cosine in [-1,1] to the positive interval. -/
def site (δ x : ℝ) : ℝ := (1+δ)/2 + (1-δ)/2*x

def nodes (n p : ℕ) (δ : ℝ) (i : Fin (count n p)) : ℝ :=
  site δ (phase (count n p)^i.val).re

theorem nodes_mem (n p : ℕ) {δ : ℝ} (hd : δ < 1) (i : Fin (count n p)) :
    nodes n p δ i ∈ Icc δ 1 := by
  have h := Complex.abs_re_le_norm (phase (count n p)^i.val)
  rw [norm_pow, phase_norm, one_pow, abs_le] at h
  unfold nodes site
  constructor <;> nlinarith [h.1,h.2]

theorem lift_site {δ x : ℝ} (hd : δ < 1) (hx : x ∈ Icc δ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ site δ z.re = x := by
  have hp : 0 < 1-δ := by linarith
  let t := (2*x-1-δ)/(1-δ)
  have hl : -1 ≤ t := (le_div_iff₀ hp).mpr (by linarith [hx.1])
  have hu : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hx.2])
  refine ⟨⟨t,Real.sqrt (1-t^2)⟩,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change t*t + Real.sqrt (1-t^2)*Real.sqrt (1-t^2) = _
    rw [← sq, ← sq,Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)]
    ring
  · change site δ t = x
    unfold site t
    field_simp
    ring

/-- Clearing one denominator in the cosine substitution. -/
def cosTop (δ : ℝ) : ℂ[X] :=
  C (((1+δ)/2:ℝ):ℂ) * X + C (((1-δ)/4:ℝ):ℂ) * (X^2+1)

theorem eval_cosTop (δ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (cosTop δ).eval z = z * (site δ z.re : ℂ) := by
  have hc := Complex.add_conj z
  have hm := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one] at hm
  push_cast at hc
  simp only [cosTop,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_one,site]
  push_cast
  linear_combination ((1-(δ:ℂ))/4) * (z * hc - hm)

def wrapped (d : ℕ) (δ : ℝ) (P : Poly) : ℂ[X] :=
  ∑ j ∈ range (d+1), C ((P.coeff j):ℂ) * X^(d-j) * (cosTop δ)^j

theorem wrapped_degree (d : ℕ) (δ : ℝ) (P : Poly) :
    (wrapped d δ P).natDegree ≤ 2*d := by
  have hd : (cosTop δ).natDegree ≤ 2 := by unfold cosTop; compute_degree!
  unfold wrapped
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_C_mul_le _ _) natDegree_pow_le).trans
  rw [natDegree_X_pow]
  have := Nat.mul_le_mul_left j hd
  omega

theorem wrapped_eval {d : ℕ} {P : Poly} (hP : P.natDegree ≤ d)
    (δ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (wrapped d δ P).eval z = z^d * ((P.eval (site δ z.re) : ℝ) : ℂ) := by
  rw [wrapped,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_pow,eval_cosTop _ hz,
    mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
    show z^d = z^(d-j) * z^j by rw [← pow_add,Nat.sub_add_cancel hj']]
  ring

theorem wrapped_norm {d : ℕ} {P : Poly} (hP : P.natDegree ≤ d)
    (δ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(wrapped d δ P).eval z‖ = |P.eval (site δ z.re)| := by
  rw [wrapped_eval hP _ hz,norm_mul,norm_pow,hz,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

theorem grid_norming (n p : ℕ) {P : Poly} {δ x : ℝ} (hd : δ < 1)
    (hP : P.natDegree ≤ 2*p*n) (hx : x ∈ Icc δ 1) :
    |P.eval x| ≤ ∑ i, |P.eval (nodes n p δ i)| := by
  have ht : (wrapped (2*p*n) δ P).natDegree < count n p :=
    (wrapped_degree _ _ _).trans_lt (by unfold count; rw [show 2*(2*p*n) = 4*p*n by ring]; omega)
  obtain ⟨z,hz,rfl⟩ := lift_site hd hx
  have hv := grid_le ht hz
  rw [wrapped_norm hP _ hz] at hv
  refine hv.trans ?_
  unfold nodes
  rw [Fin.sum_univ_eq_sum_range
    (fun i => |P.eval (site δ (phase (count n p)^i).re)|) (count n p)]
  exact le_of_eq (sum_congr rfl (fun i _ =>
    wrapped_norm hP _ (by simp [norm_pow,phase_norm])))

/-- Sum of both nonnegative sample errors. The polynomial may have
arbitrary parity. -/
def moment (n p : ℕ) (δ : ℝ) (P : Poly) : ℝ :=
  ∑ i, ((P.eval (nodes n p δ i)-1)^(2*p) + (P.eval (-nodes n p δ i)+1)^(2*p))

theorem moment_nonneg (n p : ℕ) (δ : ℝ) (P : Poly) : 0 ≤ moment n p δ P := by
  apply sum_nonneg
  intro i _
  exact add_nonneg ((even_two_mul p).pow_nonneg _) ((even_two_mul p).pow_nonneg _)

theorem moment_le (n p : ℕ) {δ ε : ℝ} {P : Poly} (hd : δ < 1) (hf : Fits P δ ε) :
    moment n p δ P ≤ (count n p : ℝ)*2*ε^(2*p) := by
  have he := even_two_mul p
  unfold moment
  calc
    _ ≤ ∑ _i : Fin (count n p), (ε^(2*p)+ε^(2*p)) := by
      apply sum_le_sum
      intro i _
      obtain ⟨ha,hb⟩ := hf.2 _ (nodes_mem n p hd i)
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha (2*p)
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb (2*p)
      rw [he.pow_abs] at h₁ h₂
      exact add_le_add h₁ h₂
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem point_moment (n p : ℕ) {δ x : ℝ} {P : Poly}
    (hd : δ < 1) (hn : P.natDegree ≤ n) (hx : x ∈ Icc δ 1) :
    |P.eval x - 1|^(2*p) ≤ moment n p δ P ∧
    |P.eval (-x) + 1|^(2*p) ≤ moment n p δ P := by
  have hplus : (P-C 1).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hn (by simp))
  have hminus : (P.comp (-X)+C 1).natDegree ≤ n := by
    apply (natDegree_add_le _ _).trans
    apply max_le _ (by simp)
    exact natDegree_comp_le.trans (by simpa using hn)
  have h₁ := grid_norming n p (P := (P-C 1)^(2*p)) hd
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hplus)) hx
  have h₂ := grid_norming n p (P := (P.comp (-X)+C 1)^(2*p)) hd
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hminus)) hx
  simp only [eval_pow,eval_sub,eval_add,eval_C,eval_comp,eval_neg,eval_X,abs_pow] at h₁ h₂
  unfold moment
  simp only [(even_two_mul p).pow_abs] at h₁ h₂ ⊢
  exact ⟨h₁.trans (sum_le_sum fun _ _ =>
      le_add_of_nonneg_right ((even_two_mul p).pow_nonneg _)),
    h₂.trans (sum_le_sum fun _ _ =>
      le_add_of_nonneg_left ((even_two_mul p).pow_nonneg _))⟩

theorem fits_of_moment (n p : ℕ) {δ : ℝ} {P : Poly}
    (hd : δ < 1) (hp : 0 < p) (hn : P.natDegree ≤ n) :
    ∃ ε : ℝ, Fits P δ ε ∧ ε^(2*p) ≤ moment n p δ P := by
  have hne : 2*p ≠ 0 := by omega
  let ε := (moment n p δ P)^((↑(2*p : ℕ) : ℝ)⁻¹)
  have hε : 0 ≤ ε := Real.rpow_nonneg (moment_nonneg _ _ _ _) _
  have heq : ε^(2*p) = moment n p δ P :=
    Real.rpow_inv_natCast_pow (moment_nonneg _ _ _ _) hne
  refine ⟨ε,⟨hε, ?_⟩,heq.le⟩
  intro x hx
  obtain ⟨ha,hb⟩ := point_moment n p hd hn hx
  rw [← heq] at ha hb
  exact ⟨(pow_le_pow_iff_left₀ (abs_nonneg _) hε hne).mp ha,
    (pow_le_pow_iff_left₀ (abs_nonneg _) hε hne).mp hb⟩

end SignBudget.Pencil
