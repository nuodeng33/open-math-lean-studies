import QMoment

noncomputable section
open Matrix MeasureTheory Filter Topology SignEnergy Finset
open scoped Classical
namespace MixedPeriods

variable {Ω : Type} [MeasurableSpace Ω]
variable {μ : Measure Ω} {d : Device Ω} {D a : ℕ}
  {f : Paint → ℝ} {g : Slot → Slot → ℝ} {z : Order21 → ℝ}

theorem shortTest (h : Geometry μ d D f g z a) (σ : Order21)
    (y : Fin 19 → ℝ) (hy : ∑ j, y j ^ 2 ≤ 1) :
    0 ≤ (D : ℝ) + ∑ j, testLine g σ j * y j := by
  let t := testLine g σ
  have hn : ∑ j, t j ^ 2 ≤ (D:ℝ)^2 := by
    have sub : (∑ j, t j ^ 2) ≤ ∑ j : Cell, g (σ none) (σ (some j)) ^ 2 := by
      have a1 := Finset.sum_le_sum_of_subset_of_nonneg
        (s := univ.image separateCell) (t := univ)
        (f := fun j => g (σ none) (σ (some j)) ^ 2)
        (subset_univ _) (fun i _ _ => sq_nonneg _)
      rw [Finset.sum_image separate_injective.injOn] at a1
      exact a1
    exact sub.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (axisNorm h σ))
  by_cases hd : (D:ℝ) = 0
  · have he (i) : t i = 0 := by
      have hi : t i ^ 2 ≤ ∑ j, t j ^ 2 :=
        single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
      rw [hd] at hn
      nlinarith
    change 0 ≤ (D:ℝ) + ∑ j, t j * y j
    simp [he,hd]
  have dd : 0 < (D:ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  have b : ∑ j, (-(2*(D:ℝ))*(t j*y j)) ≤ ∑ j, (t j ^ 2 + (D:ℝ)^2*y j^2) :=
    sum_le_sum fun j _ => by nlinarith [sq_nonneg (t j+(D:ℝ)*y j)]
  rw [← mul_sum,sum_add_distrib,← mul_sum] at b
  change 0 ≤ (D:ℝ) + ∑ j, t j * y j
  apply nonneg_of_mul_nonneg_right _ dd
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (D:ℝ))]

theorem reuse (h : Geometry μ d D f g z a) : LocalTests D f g :=
  ⟨h.origin,h.cshape,h.vshape,h.pair,groupsOk h,shortTest h⟩

theorem pair20 {p q : Cell} (hpq : p ≠ q) (g : Slot → Slot → ℝ) (j : Cell) :
    sqMass (fun σ : Order21 => g (σ (some p)) (σ (some q))) =
    sqMass (fun σ : Order21 => g (σ none) (σ (some j))) := by
  let τ : Order21 := Equiv.swap (some p) none * Equiv.swap (some q) (some j)
  have h₁ : τ none = some p := by
    simp [τ,Equiv.swap_apply_of_ne_of_ne]
  have h₂ : τ (some j) = some q := by
    unfold τ
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne]
    · simp [Ne.symm hpq]
    · simp
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change g (σ (some p)) (σ (some q)) ^ 2 = g ((σ * τ) none) ((σ * τ) (some j)) ^ 2
  rw [Equiv.Perm.mul_apply σ τ,Equiv.Perm.mul_apply σ τ,h₁,h₂]

end MixedPeriods
