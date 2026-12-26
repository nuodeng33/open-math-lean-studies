module

public import RA18.StrictAlternative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite alternative for strict joint changes of rows and weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset

theorem nonneg_price {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (h : ∀ v, ¬ ∀ i, 0 < (M *ᵥ v) i) :
    ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, ∑ i, p i * M i j = 0 := by
  classical
  let S := {x : ι → ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ j, ∑ i, p i * M i j = x j}
  have hc : Convex ℝ S := by
    rintro x ⟨p,hp,ha,hx⟩ y ⟨q,hq,hb,hy⟩ a b h₁ h₂ he
    refine ⟨fun i => a*p i + b*q i,fun i => add_nonneg (mul_nonneg h₁ (hp i))
      (mul_nonneg h₂ (hq i)),?_,fun j => ?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum,ha,hb,mul_one,mul_one,he]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hx,hy]
    rfl
  have hs : convexHull ℝ (Set.range M) ⊆ S := by
    refine convexHull_min ?_ hc
    rintro _ ⟨i,rfl⟩
    refine ⟨fun k => if i=k then 1 else 0,fun k => ?_,?_,fun j => ?_⟩
    · by_cases e : i=k <;> simp [e]
    · simp
    simp [ite_mul]
  suffices (0 : ι → ℝ) ∈ convexHull ℝ (Set.range M) from hs this
  by_contra hn
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range M).isCompact_convexHull ℝ).isClosed hn
  rw [map_zero] at hf
  let E (i : ι) : ι → ℝ := Pi.single i 1
  apply h (fun j => f (E j))
  intro i
  have hq := hf.trans (hu (M i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
  conv_rhs at hq => rw [pi_eq_sum_univ' (M i),map_sum]
  simpa only [map_smul,smul_eq_mul,E,mulVec,dotProduct] using hq

end RA18.Weight
