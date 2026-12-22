module

public import StructureCompetition.MomentComparison.Comparison

/-! A comparison with polynomially deteriorating cost still transfers a positive power. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem power_estimate {C a u r : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → u^2 ≤ ε + C*ε^(-a)*r) :
    u ≤ Real.sqrt (1+C) * r^(1/(2+2*a)) := by
  by_cases hz : r = 0
  · subst r
    have hu : u^2 ≤ 0 := by
      apply le_of_forall_pos_lt_add
      intro δ hd
      have ht := h (min (δ/2) 1) (lt_min (by positivity) one_pos) (min_le_right _ _)
      rw [mul_zero,add_zero] at ht
      linarith [min_le_left (δ/2) (1:ℝ)]
    rw [Real.zero_rpow (by positivity : (1:ℝ)/(2+2*a) ≠ 0),mul_zero]
    nlinarith
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  let b := (1:ℝ)/(1+a)
  have hb : 0 < b := by unfold b; positivity
  have he : (r^b)^(-a)*r = r^b := by
    rw [← Real.rpow_mul hr,← Real.rpow_add_one hp.ne']
    congr 1
    unfold b
    field_simp
    ring
  have hs := h (r^b) (Real.rpow_pos_of_pos hp _) (Real.rpow_le_one hr hr1 hb.le)
  rw [mul_assoc C,he] at hs
  have e : (r^(1/(2+2*a)))^2 = r^b := by
    rw [← Real.rpow_two,← Real.rpow_mul hr]
    congr 1
    unfold b
    field_simp
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr _))
  rw [mul_pow,e,Real.sq_sqrt (by positivity : 0 ≤ 1+C)]
  linarith

variable {K : Cone E} {L : Cone F} {A : Set (Sym E →ₗ[ℝ] Sym F)} {C a : ℝ} {p : F}

def Conditioned (A : Set (Sym E →ₗ[ℝ] Sym F)) (C a : ℝ) (p : F) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ Y ∈ closure (within A (C * ε ^ (-a))), nuclear (atom p - Y) ≤ ε

theorem power_transfer (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hcost : Conditioned A C a p) (hc : 0 ≤ C) (ha : 0 ≤ a) (hr : K.ratio ≤ 1) :
    L.error ≤ Real.sqrt (1+C) * K.ratio^(1/(2+2*a)) := by
  apply power_estimate hc ha K.ratio_nonneg hr
  intro ε he h1
  obtain ⟨Y,hy,hd⟩ := hcost ε he h1
  exact approximate h hp hw hy hd

end

end StructureCompetition.MomentComparison
