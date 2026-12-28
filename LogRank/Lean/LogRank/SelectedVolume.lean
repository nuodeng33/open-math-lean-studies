module

public import LogRank.WalshShear

/-! Existential bound on the selected minor in every dimension,
including an empty accepted set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {f : Bits (n+1) → Bool}

def combine (P : Piece (join f) A) (Q : Piece (meet f) B) : Piece f (A ⊕ B) where
  row := rows P Q
  col := cols P Q
  exp := P.exp + Q.exp + Fintype.card B
  list := by
    intro g
    rw [Fintype.sum_sum_type,total_add,← P.list,← Q.list]
    rfl
  volume := det_step P Q
  price := by
    rw [Fintype.card_sum]
    push_cast
    have ht := bias_split f
    rw [P.size,Q.size] at ht
    linarith only [ht,P.price,Q.price]

def Selected (h : Bits n → Bool) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A), Nonempty (Piece h A)

theorem selected_zero (h : Bits 0 → Bool) : Selected h := by
  let x : Bits 0 := fun i => Fin.elim0 i
  have he : ∀ g, total h g = values h x * g x := by
    intro g
    exact Fintype.sum_unique _ |>.trans (congrArg (fun z => values h z * g z) (Subsingleton.elim _ x))
  by_cases hh : h x
  · refine ⟨Unit,inferInstance,inferInstance,⟨⟨fun _ => x,fun _ => x,0,?_,?_,?_⟩⟩⟩
    · intro g
      simp [he,values,hh]
    · simp [det_unique,minor,character]
    simp [bias]
  refine ⟨Empty,inferInstance,inferInstance,⟨⟨fun _ => x,fun _ => x,0,?_,?_,?_⟩⟩⟩
  · intro g
    simp [he,values,hh]
  · simp
  simp [bias]

theorem selected (h : Bits n → Bool) : Selected h := by
  induction n with
  | zero => exact selected_zero h
  | succ n ih =>
    obtain ⟨U,fu,du,⟨p⟩⟩ := ih (join h)
    obtain ⟨V,fv,dv,⟨q⟩⟩ := ih (meet h)
    exact ⟨U ⊕ V,inferInstance,inferInstance,⟨combine p q⟩⟩

end LogRank.Walsh
