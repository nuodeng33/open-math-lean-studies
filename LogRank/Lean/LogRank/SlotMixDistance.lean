module

public import LogRank.SlotMixDensity

/-! Control the trace distance by the two centered covariances. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
variable [Nonempty X] [Nonempty Y]

def deviation (a : X → D → ℝ) (P : Matrix X I ℝ) :=
  nuclear (density (signal a P) - white D ⊗ₖ density P)

omit [Fintype I] [Nonempty X] in
theorem batch_eq (P : Matrix X I ℝ) : (batch P)ᵀ * batch P = density P :=
  SlotMove.batch_cov P

omit [Nonempty X] in
theorem left_cost (a : X → D → ℝ) (P : Matrix X I ℝ) (hq : ∀ j, Q j ⬝ᵥ Q j = 1) :
    nuclear (density (left a P Q) - (white D ⊗ₖ density P) ⊗ₖ density Q) ≤ deviation a P := by
  have h := SlotFidelity.nuclear_tensor (density (signal a P) - white D ⊗ₖ density P) (batch Q)
  rw [batch_eq,mass_one hq,mul_one] at h
  rw [left,kronecker,show density (signal a P) ⊗ₖ density Q -
    (white D ⊗ₖ density P) ⊗ₖ density Q =
    (density (signal a P) - white D ⊗ₖ density P) ⊗ₖ density Q by
      ext i j; simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]]
  exact h

omit [Nonempty Y] in
theorem right_cost (b₀ : Y → D → ℝ) (Q : Matrix Y J ℝ) (hp : ∀ i, P i ⬝ᵥ P i = 1) :
    nuclear (density (right b₀ P Q) - (white D ⊗ₖ density P) ⊗ₖ density Q) ≤ deviation b₀ Q := by
  have h := left_cost b₀ Q hp
  rw [left,kronecker] at h
  rw [opposite,common]
  exact (Volume.reindex (density (signal b₀ Q) ⊗ₖ density P -
    (white D ⊗ₖ density Q) ⊗ₖ density P) (perm D I J) (perm D I J)).trans_le h

theorem distance (a : X → D → ℝ) (b₀ : Y → D → ℝ) (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (hq : ∀ j, Q j ⬝ᵥ Q j = 1) :
    nuclear (density (left a P Q) - density (right b₀ P Q)) ≤ deviation a P + deviation b₀ Q := by
  let C := (white D ⊗ₖ density P) ⊗ₖ density Q
  rw [← sub_sub_sub_cancel_right (density (left a P Q)) _ C]
  exact (SlotPerturb.nuclear_sub _ _).trans (add_le_add (left_cost a P hq) (right_cost b₀ Q hp))

end LogRank.SlotMix
