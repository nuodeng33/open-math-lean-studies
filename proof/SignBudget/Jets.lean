module

public import SignBudget.Model

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Jets

/-- A finite family of separating linear observations detects coefficient
convergence on a space of polynomials of bounded degree. -/
theorem recover {ι : Type} [Fintype ι] {N : ℕ}
    (M : ι → Poly →ₗ[ℝ] ℝ)
    (det : ∀ p : Poly, p.natDegree ≤ N → (∀ i, M i p = 0) → p = 0)
    (p : ℕ → Poly) (dp : ∀ n, (p n).natDegree ≤ N)
    (lim : ∀ i, Tendsto (fun n => M i (p n)) atTop (𝓝 0))
    (j : ℕ) : Tendsto (fun n => (p n).coeff j) atTop (𝓝 0) := by
  let S := degreeLE ℝ (N : WithBot ℕ)
  let A : S →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (M i).comp S.subtype
  have hA : A.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (det f (natDegree_le_of_degree_le (mem_degreeLE.mp f.2))
      (fun i => congrFun hf i))
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective hA
  let D := ((lcoeff ℝ j).comp S.subtype).comp B
  let seq (n : ℕ) : S := ⟨p n,mem_degreeLE.mpr (degree_le_of_natDegree_le (dp n))⟩
  have hc : Continuous D := D.continuous_of_finiteDimensional
  have hl : Tendsto (fun n => A (seq n)) atTop (𝓝 0) := tendsto_pi_nhds.mpr lim
  have hzero := (hc.tendsto 0).comp hl
  have key (n : ℕ) : D (A (seq n)) = (p n).coeff j := by
    change (lcoeff ℝ j) (S.subtype ((B.comp A) (seq n))) = _
    rw [hB]
    rfl
  simpa only [Function.comp_def,key,map_zero] using hzero

theorem on_interval {N : ℕ} (p : ℕ → Poly) (dp : ∀ n, (p n).natDegree ≤ N)
    (lim : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => (p n).eval x) atTop (𝓝 0))
    (j : ℕ) : Tendsto (fun n => (p n).coeff j) atTop (𝓝 0) := by
  let u (i : Fin (N+1)) := (i.val : ℝ) / (N+1 : ℝ)
  have hu : Function.Injective u := by
    intro i j he
    have H : (i.val : ℝ) = (j.val : ℝ) :=
      (div_left_inj₀ (show (N+1:ℝ) ≠ 0 by positivity)).mp he
    exact Fin.ext (by exact_mod_cast H)
  have hv (i : Fin (N+1)) : u i ∈ Icc (0:ℝ) 1 := by
    unfold u
    refine ⟨by positivity, (div_le_one (by positivity : 0 < (N+1:ℝ))).mpr ?_⟩
    exact_mod_cast i.isLt.le
  exact recover (N := N) (fun i => leval (u i))
    (fun f hf he => f.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hu he (by simp; omega))
    p dp (fun i => lim (u i) (hv i)) j

/-- Extract low Taylor coefficients from a uniform estimate on moving
intervals. The leading and higher coefficients need not be bounded. -/
theorem moving {N r : ℕ} (p : ℕ → Poly) (dp : ∀ n, (p n).natDegree ≤ N)
    (a : ℝ) (t b : ℕ → ℝ) (ht : ∀ n, t n ≠ 0) (ht' : ∀ n, |t n| ≤ 1)
    (hb : Tendsto b atTop (𝓝 0))
    (bound : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |(p n).eval (t n*x + a)| ≤ b n * |t n|^r)
    (j : ℕ) (hj : j ≤ r) :
    Tendsto (fun n => (taylor a (p n)).coeff j) atTop (𝓝 0) := by
  let q (n : ℕ) := C ((t n ^ r)⁻¹) * (taylor a (p n)).comp (C (t n)*X)
  have dq (n : ℕ) : (q n).natDegree ≤ N := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [natDegree_taylor]
    exact (Nat.mul_le_mul (dp n) ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans
      (by simp)
  have hq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      Tendsto (fun n => (q n).eval x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hb
    simp only [q,Real.norm_eq_abs,eval_mul,eval_comp,eval_X,eval_C,taylor_eval,
      abs_mul,abs_inv,abs_pow]
    rw [inv_mul_le_iff₀ (pow_pos (abs_pos.mpr (ht n)) r),mul_comm (|t n|^r)]
    exact bound n x hx
  have hh (n : ℕ) : (taylor a (p n)).coeff j = (q n).coeff j * (t n)^(r-j) := by
    rw [show (q n).coeff j = (t n^r)⁻¹ * ((taylor a (p n)).coeff j * t n^j) by
      simp only [q, coeff_C_mul,comp_C_mul_X_coeff]]
    rw [mul_assoc, mul_assoc, ←pow_add, Nat.add_sub_of_le hj]
    field_simp [ht n]
  refine squeeze_zero_norm (a := fun n => ‖(q n).coeff j‖) ?_
    ((tendsto_zero_iff_norm_tendsto_zero).mp (on_interval q dq hq j))
  intro n
  rw [hh,Real.norm_eq_abs,abs_mul,abs_pow,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (ht' n))

theorem taylor_dvd {f : Poly} {a : ℝ} {r : ℕ}
    (h : ∀ j < r, (taylor a f).coeff j = 0) : (X-C a)^r ∣ f := by
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr h
  refine ⟨taylor (-a) g, ?_⟩
  have e := congrArg (taylor (-a)) hg
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,
    taylor_X,map_neg,sub_eq_add_neg] using e

theorem taylor_zero_low {f : Poly} {a : ℝ} {r : ℕ}
    (h : (X-C a)^r ∣ f) {j : ℕ} (hj : j < r) : (taylor a f).coeff j = 0 := by
  obtain ⟨g,rfl⟩ := h
  rw [taylor_mul,taylor_pow,taylor_X_sub_C]
  exact (X_pow_dvd_iff.mp (dvd_mul_right _ _)) j hj

def point (b : Bool) : ℝ := if b then 1 else -1

/-- Two jets of length r determine every polynomial of degree below 2r. -/
theorem two_points {N r : ℕ} (hr : N < 2*r)
    (p : ℕ → Poly) (dp : ∀ n, (p n).natDegree ≤ N)
    (lim : ∀ b j, j < r →
      Tendsto (fun n => (taylor (point b) (p n)).coeff j) atTop (𝓝 0))
    (j : ℕ) : Tendsto (fun n => (p n).coeff j) atTop (𝓝 0) := by
  let M (i : Bool × Fin r) : Poly →ₗ[ℝ] ℝ := (lcoeff ℝ i.2.val).comp (taylor (point i.1))
  apply recover M _ p dp (fun i => lim _ _ i.2.isLt) j
  intro f hf he
  have hd (b : Bool) : (X-C (point b))^r ∣ f :=
    taylor_dvd (fun j hj => he (b,⟨j,hj⟩))
  have h : IsCoprime (X-C (point true)) (X-C (point false)) :=
    isCoprime_X_sub_C_of_isUnit_sub (by norm_num [point,isUnit_iff_ne_zero])
  by_contra hne
  have hl := (natDegree_le_of_dvd (h.pow.mul_dvd (hd true) (hd false)) hne).trans hf
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at hl
  omega


theorem moving_ends {m r N : ℕ} (hm : 2^m ≤ N)
    (p : ℕ → Poly) (δ ε b : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (h1 : ∀ n, δ n < 1)
    (hp : ∀ n, Feasible m (p n)) (hfit : ∀ n, Fits (p n) (δ n) (ε n))
    (herr : ∀ n, ε n ≤ b n*(1-δ n)^r)
    (hb : Tendsto b atTop (𝓝 0)) (w : Bool) (j : ℕ) (hj : j ≤ r) :
    Tendsto (fun n => (taylor (point w) (p n-C (point w))).coeff j) atTop (𝓝 0) := by
  let t (n : ℕ) := -(point w)*(1-δ n)
  have he (n : ℕ) : |t n| = 1-δ n := by
    have hx := h1 n
    cases w <;> simp [t,point,abs_of_pos (show 0 < 1-δ n by linarith),
      abs_of_neg (show δ n - 1 < 0 by linarith)]
  have ht (n : ℕ) : t n ≠ 0 := by
    rw [← abs_pos, he]
    exact sub_pos.mpr (h1 n)
  have ht' (n : ℕ) : |t n| ≤ 1 := by rw [he]; linarith [hδ n]
  have dp (n : ℕ) : (p n-C (point w)).natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le ((hp n).bound.trans hm) (by simp))
  have hv (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |(p n-C (point w)).eval (t n*x+point w)| ≤ b n*|t n|^r := by
    have hz : 1-(1-δ n)*x ∈ Icc (δ n) 1 := by
      obtain ⟨hl,hu⟩ := hx
      constructor <;> nlinarith [h1 n]
    obtain ⟨hu,hl⟩ := (hfit n).2 _ hz
    rw [he,eval_sub,eval_C]
    apply le_trans _ (herr n)
    cases w
    · rw [show t n*x+point false = -(1-(1-δ n)*x) by simp [t,point];ring]
      simpa [point] using hl
    · rw [show t n*x+point true = 1-(1-δ n)*x by simp [t,point];ring]
      exact hu
  exact moving (r := r) _ dp (point w) t b ht ht' hb hv j hj

end Jets
end SignBudget
