module

public import LogRank.EvenLengths

/-! The lower rank is witnessed by an identity submatrix. The example
does not need grids with side larger than its own rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


theorem tree_surject (n : ℕ) (b : Bool) : ∃ z, tree n z = b := by
  induction n with
  | zero => exact ⟨fun _ => b,rfl⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    let g : Fin 4 → Leaf n → Bool := fun j => if j=1 then u else fun _ => true
    let v := (FourTree.split Bool).symm g
    have hs (j : Fin 4) : sub v j = g j :=
      congrFun ((FourTree.split Bool).apply_symm_apply g) j
    refine ⟨v,?_⟩
    rw [tree,hs,hs,hs,hs]
    cases b <;> simp [g,tree_true,hu,FourTree.gate]

theorem rank_address_floor (n q : ℕ) : q ≤ (bitMatrix (address n q)).rank := by
  choose z hz using tree_surject n
  let l (i : Fin q) : Word n q := fun w j => z (decide (i=j)) w
  let r (j : Fin q) : Label n q := fun _ => j
  have he : (bitMatrix (address n q)).submatrix l r = 1 := by
    ext i j
    change (if tree n (z (decide (i=j))) then (1:ℝ) else 0) = _
    simp [hz,Matrix.one_apply]
  have hc := (bitMatrix (address n q)).rank_submatrix_le l r
  rwa [he,Matrix.rank_one,Fintype.card_fin] at hc

theorem side_rank_floor (n : ℕ) : side n ≤ (bitMatrix (address n (letters n))).rank := by
  apply le_trans _ (rank_address_floor _ _)
  unfold letters alphabet
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  exact Nat.le_mul_of_pos_left _ (by decide)

end LogRank.ParityGrid
