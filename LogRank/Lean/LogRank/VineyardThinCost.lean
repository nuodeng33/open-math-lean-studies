module

public import LogRank.VineyardThinFirst
public import LogRank.VineyardThinHigh

/-! Global operator control, independent of all passive coordinates.
The linear block uses the covariance bound. The remaining blocks
use the second moment of the Gram entries before any restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

theorem Cloud.tensor_cost (h : Cloud z D r θ) (hb : ∀ n x, en (B n x) ≤ 1) :
    Cost (tensor D θ z B) (2*(Fintype.card X : ℝ)/(r*θ^2)) := by
  let F : Fin D → X → J → ℝ := fun n x => if n.val = 0 then B n x else 0
  let G : Fin D → X → J → ℝ := fun n x => if n.val = 0 then 0 else B n x
  have hf : ∀ n x, en (F n x) ≤ 1 := by
    intro n x
    by_cases hn : n.val = 0
    · simpa [F,hn] using hb n x
    simp [F,hn,en]
  have hg : ∀ n x, en (G n x) ≤ 1 := by
    intro n x
    by_cases hn : n.val = 0
    · simp [G,hn,en]
    simpa [G,hn] using hb n x
  have hc := h.first_cost hf (fun n hn x => by simp [F,hn])
  have hd := h.high_cost hg (fun n hn x => by simp [G,hn])
  have he : tensor D θ z B = tensor D θ z F + tensor D θ z G := by
    ext x i
    by_cases hn : i.1.val = 0 <;> simp [tensor,F,G,hn]
  have hr := h.pos
  have ht := h.theta
  intro u
  rw [he,add_mulVec]
  refine (en_add _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add (hc u) (hd u))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (en_nn u)
  have hs := pow_le_one₀ ht.le h.small (n := 2)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card X)),
    Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

theorem Cloud.tensor_sum (h : Cloud z D r θ) (hb : ∀ n x, en (B n x) ≤ 1)
    (u : Joint I J D → ℝ) :
    r*θ^2*(∑ x, ((tensor D θ z B *ᵥ u) x)^2) ≤ 2*(Fintype.card X:ℝ)*en u := by
  have he := h.tensor_cost hb u
  have hr := h.pos
  have ht := h.theta
  rw [en_sum,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm] at he
  exact he

end LogRank.Vineyard
