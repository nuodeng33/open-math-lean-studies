import OutletThree

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {a b : ℕ}

def insertFirst (x : Fin a → Fin a) : Fin (a+1) → Fin (a+1) :=
  Fin.cons 0 (fun i => (x i).succ)

theorem insert_id : insertFirst (id : Fin a → Fin a) = id := by
  ext i
  cases i using Fin.cases <;> simp [insertFirst]

theorem insert_swap (x : Fin a → Fin a) (i j : Fin a) :
    insertFirst (x ∘ Equiv.swap i j) =
      insertFirst x ∘ Equiv.swap i.succ j.succ := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Equiv.swap_apply_def,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j),insertFirst]
  | succ k =>
    by_cases hi : k = i
    · subst k; simp [insertFirst]
    by_cases hj : k = j
    · subst k; simp [insertFirst]
    simp [Equiv.swap_apply_def,hi,hj,insertFirst]

def reduce (c : Sector (a+1) b (a+1) b) (x : Fin a → Fin a) :=
  c (insertFirst x) id id

theorem reduced_sign {c : Sector (a+1) b (a+1) b} (h : Signed c) :
    ChangesSign (reduce c) := by
  intro i j hn w
  unfold reduce
  rw [insert_swap]
  exact h.1 id id _ _ (fun t => hn (Fin.succ_injective _ t)) (insertFirst w)

theorem remaining_volume {c : Sector (a+1) b (a+1) b} (h : Signed c)
    (x : Fin a → Fin a) :
    reduce c x = delta (Equiv.refl _) x * c id id id := by
  have he := top_word (reduced_sign h) (Equiv.refl _) x
  simpa only [Equiv.coe_refl,reduce,insert_id] using he

end
end RulingTrace
