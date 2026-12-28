module

public import SignBudget.Locate
public import SignBudget.Compiler
public import SignBudget.DegreeBound

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

open Pencil

/-- A finite scale obtained from coefficient ratios and Sturm tests.
The expression has no real minimizer or infimum as an input. -/
def scaleAt (m p : ℕ) (δ : ℝ) : ℝ :=
  (locate (score m p δ)) ^ (↑(2*p : ℕ) : ℝ)⁻¹

def ratioAt (m p : ℕ) : ℝ :=
  (4 * ↑(count (2^m) p) : ℝ) ^ (↑(2*p : ℕ) : ℝ)⁻¹

/-- The default precision is part of the formula and depends only on m. -/
def estimate (m : ℕ) (δ : ℝ) : ℝ := scaleAt m (2^m) δ

def loss (m : ℕ) : ℝ := (2:ℝ) ^ ((2*(m:ℝ)+5) / 2^(m+1))

theorem positive_error (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) : 0 < E m δ := by
  have : 0 < 1-δ := by linarith
  exact lt_of_lt_of_le (by positivity) (degree_lower m hδ h1)

theorem score_nonneg (m p : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) :
    0 ≤ MvPolynomial.eval z (score m p δ) := by
  obtain ⟨P,_,h⟩ := score_sound m p δ z
  rw [h]
  exact moment_nonneg _ _ _ _

/-- A lower bound on the moment infimum, even if it is not attained. -/
theorem score_lower (m p : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hp : 0 < p) :
    E m δ ^ (2*p) ≤ infVal (score m p δ) := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨P,hP,h⟩ := score_sound m p δ z
  obtain ⟨ε,he,hl⟩ := fits_of_moment (2^m) p h1 hp hP.bound
  simp only [h]
  exact (pow_le_pow_left₀ (positive_error m hδ h1).le (E_le hP he) _).trans hl

/-- Arbitrary positive precision parameter. -/
theorem precision (m p : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hp : 0 < p) :
    E m δ ≤ scaleAt m p δ ∧ scaleAt m p δ ≤ ratioAt m p * E m δ := by
  have hE := positive_error m hδ h1
  have hL := score_lower m p hδ h1 hp
  have hU : 0 < infVal (score m p δ) := lt_of_lt_of_le (by positivity) hL
  have hr : 0 < width m := by unfold width; positivity
  obtain ⟨lo,hi⟩ := locate_bounds hr (score_nonneg m p δ) hU
  have hc : 0 < (count (2^m) p:ℝ) := by unfold count; positivity
  have ht : 0 < ratioAt m p := by unfold ratioAt; positivity
  constructor
  · have hh := Real.rpow_le_rpow (by positivity) (hL.trans lo)
      (show 0 ≤ (↑(2*p : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hE.le (by positivity)] at hh
    exact hh
  · rw [mul_comm, ← div_le_iff₀ ht]
    apply le_E
    intro P hP ε he
    obtain ⟨z,hz⟩ := score_complete p δ hP
    have hv := infVal_le_eval (score_nonneg m p δ) z
    rw [hz] at hv
    have hu : locate (score m p δ) / (4 * ↑(count (2^m) p) : ℝ) ≤ ε^(2*p) := by
      rw [div_le_iff₀ (by positivity)]
      apply hi.trans
      apply (mul_le_mul_of_nonneg_left (hv.trans (moment_le _ _ h1 he)) (by norm_num : (0:ℝ) ≤ 2)).trans
      exact le_of_eq (by ring)
    unfold scaleAt ratioAt
    rw [← Real.div_rpow (hU.le.trans lo) (by positivity)]
    have hj := Real.rpow_le_rpow (by exact div_nonneg (hU.le.trans lo) (by positivity)) hu
      (show 0 ≤ (↑(2*p : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast he.1 (by positivity)] at hj
    exact hj

theorem ratio_le (m : ℕ) : ratioAt m (2^m) ≤ loss m := by
  unfold ratioAt loss Pencil.count
  push_cast
  rw [div_eq_mul_inv, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), pow_succ]
  rw [mul_comm ((2:ℝ)^m) 2]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have hh : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  rw [show 2*(m:ℝ)+5 = ((↑(m+m+5 : ℕ)):ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_add, pow_add]
  nlinarith

/-- Matching uniform upper and lower bounds for the unrestricted error. -/
theorem matching (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    0 < estimate m δ ∧ estimate m δ / loss m ≤ E m δ ∧ E m δ ≤ estimate m δ := by
  obtain ⟨lo,hi⟩ := precision m (2^m) hδ h1 (by positivity)
  have he := positive_error m hδ h1
  refine ⟨he.trans_le lo,?_,lo⟩
  rw [div_le_iff₀ (by unfold loss; positivity),mul_comm]
  exact hi.trans (mul_le_mul_of_nonneg_right (ratio_le m) he.le)

theorem loss_tendsto : Tendsto loss atTop (𝓝 1) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have h' := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have h₀ : Tendsto (fun m : ℕ => (2*(m:ℝ)+5) / 2^(m+1)) atTop (𝓝 0) := by
    have k := h.add (h'.const_mul (5/2:ℝ))
    simp only [pow_one, pow_zero, mul_zero, zero_add] at k
    refine k.congr' (Eventually.of_forall fun m => ?_)
    simp only [pow_succ]
    field_simp
  have h₂ : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have ht := h₂.rpow h₀ (Or.inl (by norm_num))
  rw [Real.rpow_zero] at ht
  exact ht

/-- In particular the same estimate is asymptotically equivalent even
along arbitrarily moving gaps. -/
theorem uniform_equivalent :
    TendstoUniformlyOn (fun m δ => estimate m δ / E m δ)
      (fun _ => (1:ℝ)) atTop (Ioo 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [loss_tendsto.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))] with m hm
  intro δ h
  obtain ⟨_,lo,hi⟩ := matching m h.1 h.2
  have hE := positive_error m h.1 h.2
  have h₁ : 1 ≤ estimate m δ / E m δ := (one_le_div hE).mpr hi
  have h₂ : estimate m δ / E m δ ≤ loss m := by
    rw [div_le_iff₀ hE, mul_comm]
    exact (div_le_iff₀ (by unfold loss; positivity : 0 < loss m)).mp lo
  rw [Real.dist_eq,abs_of_nonpos (by linarith)]
  linarith

end SignBudget
