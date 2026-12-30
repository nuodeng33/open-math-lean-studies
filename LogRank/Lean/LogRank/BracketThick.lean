module

public import LogRank.BracketUniversal
public import LogRank.BracketPrice

/-! One common central region survives inside every response
class, with no dependence of the exceptional fraction on either domain size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}

variable [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E]
  [FiniteDimensional ℝ E]

theorem multiple (hc : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (u : Y → E) (hk : finrank ℝ E < k) (h₁ : k ≤ s) (h₂ : s ≤ (bitMatrix f).rank)
    (ht : t ≤ (bitMatrix f).rank) (ha : 28*k+10*t+4+m ≤ a) :
    let r := (bitMatrix f).rank
    (deep u s).Nonempty ∧
    (univ.filter fun l : Fin t → X => ¬survives f u s (reserve (64*r) s t) l).card *
      r^m ≤ Fintype.card X^t := by
  let _ := hc.right
  let r := (bitMatrix f).rank
  obtain ⟨D,hd,hb,hi⟩ := universal hr h₁ (by omega : 0 < k) h₂ ((score_rank u).trans hk)
  have hr' : (bitMatrix f).rank ≤ 64*r := by unfold r; omega
  have hu := (from_cover hc hr' u hd hb hi t).trans
    (Nat.mul_le_mul_right _ (cost_paid hr (h₁.trans h₂) h₂ ht))
  have hp : r^m * r^(28*k+t+(3+9*t+1)) ≤ r^a := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by unfold r;omega) (by omega)
  refine ⟨centre u (hk.trans_le h₁),?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (bitMatrix f).rank ^ (28*k+t+(3+9*t+1)))
  rw [mul_assoc,mul_comm (Fintype.card X^t)]
  exact (Nat.mul_le_mul_left _ hp).trans hu

end LogRank.Bracket
