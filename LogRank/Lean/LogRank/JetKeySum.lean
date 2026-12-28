module

public import LogRank.JetCutColumns

/-! Separate the empty word from a nonempty word with its first letter distinguished. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

def prepend (d : ℕ) (z : Z) (w : Key Z d) : Key Z (d+1) :=
  ⟨z :: w.val, Nat.succ_le_succ w.property⟩

def decomposeKey (Z : Type) (d : ℕ) :
    Option (Z × Key Z d) ≃ Key Z (d+1) where
  toFun
    | none => empty Z (d+1)
    | some p => prepend d p.1 p.2
  invFun
    | ⟨[],_⟩ => none
    | ⟨z::w,h⟩ => some (z,⟨w,Nat.le_of_succ_le_succ h⟩)
  left_inv o := by
    rcases o with _|⟨_,_,_⟩ <;> rfl
  right_inv w := by
    rcases w with ⟨_|⟨_,_⟩,_⟩ <;> rfl

variable [Fintype Z]

theorem key_sum_zero (f : Key Z 0 → ℝ) :
    (∑ w, f w) = f (empty Z 0) := by
  apply sum_eq_single_of_mem _ (mem_univ _)
  intro w _ h
  exact False.elim (h (Subtype.ext (List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero w.property))))

theorem key_sum_succ (f : Key Z (d+1) → ℝ) :
    (∑ w, f w) = f (empty Z (d+1)) + ∑ z, ∑ w, f (prepend d z w) := by
  rw [← Fintype.sum_equiv (decomposeKey Z d) (f ∘ decomposeKey Z d) f (fun _ => rfl),
    Fintype.sum_option,Fintype.sum_prod_type]
  rfl

end LogRank.Jet
