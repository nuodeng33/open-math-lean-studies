module

public import LogRank.VineyardExceptional
public import LogRank.VineyardUniform

/-! Charge every exceptional column at once, even when the constant values differ. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {f : X → Y → Bool} {U : Finset X} {S : Finset ↥U}
    {u : ↥U → I → ℝ} {a : ℕ}

omit [Fintype Y] in
theorem Model.rows (h : Model f k n D θ U u S) :
    (Fintype.card X:ℝ) ≤ 2*fee k n D θ*S.card := by
  let _ := h.pop.to_subtype
  have he := h.ready.half
  rw [Fintype.card_coe] at he
  have hf : 0 ≤ fee k n D θ := by
    have hp := h.ready.theta
    unfold fee allowance budget
    positivity
  exact h.retained.trans ((mul_le_mul_of_nonneg_left he hf).trans_eq (by ring))

theorem Model.count (h : Model f k n D θ U u S) (g : Stable f 0 a) :
    ((exceptions f S).card:ℝ)*(stableRank f:ℝ)^a ≤ 2*fee k n D θ * Fintype.card Y := by
  let _ := g.left
  have hc := (g.rank (ambient S) (exceptions f S)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (exception_rank f S) a))
  rw [stable_ambient_card,one_pow,mul_one] at hc
  have ht : (S.card:ℝ) * (exceptions f S).card * (stableRank f:ℝ)^a ≤
      (Fintype.card X:ℝ) * Fintype.card Y := by exact_mod_cast hc
  let _ := h.pop.to_subtype
  apply le_of_mul_le_mul_left _ (by exact_mod_cast card_pos.mpr h.ready.nonempty : 0 < (S.card:ℝ))
  linarith only [ht,mul_le_mul_of_nonneg_right h.rows (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]

end LogRank.Vineyard
