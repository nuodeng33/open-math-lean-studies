module

public import RankCompetition.NR01.ShadowExtrema
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Positive representatives of linear forms
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

variable {x y : I → ℝ}


variable [DecidableEq I]

def coeffs (f : (I → ℝ) →ₗ[ℝ] ℝ) : I → ℝ := fun i => f (Pi.single i 1)

theorem coeffs_eval (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) : weight (coeffs f) x = f x := by
  rw [weight_apply]
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      apply sum_congr rfl
      intro i _
      have h : Pi.single i (x i) = x i • (Pi.single i 1 : I → ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [h,map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

/-- Positive extension is applicable because the affine slice has a
strictly positive point. -/
theorem positive_weights (hb : b ∈ W) (hpos : ∀ i, 0 < b i)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (hn : ∀ x ∈ W, (∀ i, 0 ≤ x i) → 0 ≤ f x) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ x ∈ W, weight u x = f x := by
  let s : PointedCone ℝ (I → ℝ) := {
    carrier := {x | ∀ i, 0 ≤ x i}
    zero_mem' := fun _ => le_rfl
    add_mem' := fun hx hy i => add_nonneg (hx i) (hy i)
    smul_mem' := fun a _ hx i => mul_nonneg a.val_nonneg (hx i)
  }
  have dense : ∀ y, ∃ x : W, (x : I → ℝ) + y ∈ s := by
    intro y
    obtain ⟨t,ht,hm⟩ := positive_step (y := y) (fun i => (hpos i).le)
      (fun i h => ((hpos i).ne' h).elim)
    refine ⟨⟨t⁻¹ • b,W.smul_mem _ hb⟩,?_⟩
    change ∀ i, 0 ≤ (t⁻¹ • b + y) i
    have he : t⁻¹ • b + y = t⁻¹ • (b+t • y) := by
      rw [smul_add,inv_smul_smul₀ ht.ne']
    rw [he]
    exact fun i => mul_nonneg (inv_pos.mpr ht).le (hm i)
  obtain ⟨g,hg,hg'⟩ := riesz_extension s (f.toPMap W)
    (fun x => hn x x.property) dense
  refine ⟨coeffs g,?_,fun x hx => (coeffs_eval g x).trans (hg ⟨x,hx⟩)⟩
  intro i
  apply hg'
  change ∀ j, 0 ≤ (Pi.single i 1 : I → ℝ) j
  intro j
  by_cases e : j = i <;> simp [e]

end RankCompetition.NR01.Odd.Slice
