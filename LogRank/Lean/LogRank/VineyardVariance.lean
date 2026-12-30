module

public import LogRank.VineyardUniform
public import LogRank.VineyardThinCost

/-! A single absolute constant for every degree in the centered second moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



theorem Cloud.variance (h : Cloud z D r θ) (ht : θ ≤ 1/8)
    (c : ℝ) {o : I → ℝ} (ho : en o ≤ 1) (F : Series I) :
    ∃ t : ℝ, r * (∑ x, (prediction D z c o F x - t)^2) ≤
      260 * Fintype.card X * weight D F := by
  obtain ⟨a,b,u,he,_,hb,hu⟩ := smooth_joint D F ho z h.theta ht
  refine ⟨c+a,?_⟩
  have he' : (fun x => prediction D z c o F x - (c+a)) =
      (fun x => z x ⬝ᵥ b) + powers D θ z *ᵥ u := by
    funext x
    rw [Pi.add_apply,prediction,he,powers]
    ring
  change en b ≤ 2 * weight D F at hb
  change en u ≤ 64*θ^2 * weight D F at hu
  have hw := (h.second b).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hx : r * (∑ x, ((powers D θ z *ᵥ u) x)^2) ≤
      128 * (Fintype.card X : ℝ) * weight D F := by
    have hp := h.theta
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < θ^2 by positivity)
    have hl := (h.tensor_sum (ones D X) u).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
    unfold powers
    linarith only [hl]
  rw [← en_sum (fun x => prediction D z c o F x - (c+a)),he']
  apply (mul_le_mul_of_nonneg_left (en_add _ _) h.pos.le).trans
  rw [en_sum,en_sum]
  linarith only [hx,hw]

end LogRank.Vineyard
