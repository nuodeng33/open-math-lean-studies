module

public import LogRank.BlockLimitQuadratic

/-! A uniform local constraint on every pair of rows near one qualifying anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : X → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

theorem short {x : X} (h : Price R D l) (hl : 0 ≤ l) (he : Expands a x R D)
    {i j : X} (hi : (a i-a x) ⬝ᵥ (a i-a x) ≤ s) (hj : (a j-a x) ⬝ᵥ (a j-a x) ≤ s) :
    let v := a i-a j
    v ⬝ᵥ v ≤ 2*((R *ᵥ v) ⬝ᵥ (R *ᵥ v)) + 8*l*s^2 := by
  intro v
  let g (i : X) := v ⬝ᵥ (a i-a x) - (R *ᵥ v) ⬝ᵥ (a i-a x)
  have hp (u : X) (hu : (a u-a x) ⬝ᵥ (a u-a x) ≤ s) :
      (g u)^2 ≤ l*s^2*(v ⬝ᵥ v) := (residual h he u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Angle.nn _) hu 2) hl) (Angle.nn _))
  have ha := hp i hi
  have hb := hp j hj
  have eq : g i - g j = v ⬝ᵥ v - (R *ᵥ v) ⬝ᵥ v := by
    unfold g
    change _ = v ⬝ᵥ (a i-a j) - (R *ᵥ v) ⬝ᵥ (a i-a j)
    simp only [dotProduct_sub]
    ring
  have ht : (v ⬝ᵥ v - (R *ᵥ v) ⬝ᵥ v)^2 ≤ 4*l*s^2*(v ⬝ᵥ v) := by
    rw [← eq]
    linarith only [ha,hb,sq_nonneg (g i + g j)]
  rcases (Angle.nn v).eq_or_lt with hz | hz
  · rw [← hz]
    exact add_nonneg (mul_nonneg (by norm_num) (Angle.nn _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ hz
  linarith only [ht,Angle.cs (R *ᵥ v) v,sq_nonneg (v ⬝ᵥ v - 2*((R *ᵥ v) ⬝ᵥ v))]

end LogRank.BlockLimit
