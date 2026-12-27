module

public import RankCompetition.NR01.TransferNineSwap

/-! A short list of coordinate exchanges transforms the
mask family by a permutation. The verification needs only
inclusion in the supplied list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def digit (r k : ℕ) : Label := ⟨((r >>> (4*k)) % 16) % 9,Nat.mod_lt _ (by decide)⟩

def act (x a b : ℕ) := if a ≤ b then exchange x a b else exchange x b a

def perform (r : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => act (perform r k x) k (digit r (k+2)).val

def Mirrors (W : Submodule ℝ Vector) (b : Vector) (x : ℕ) :=
  ∃ e : Equiv.Perm Label, ∀ v : Points W b, x.testBit (index (mask e v)) = true

variable {W : Submodule ℝ Vector} {b : Vector} {x : ℕ}

lemma mirrors (e : Equiv.Perm Label) : Mirrors W b (word (family W b e)) :=
  ⟨e,fun v => (test_word _ _).mpr (mem_family.mpr ⟨v,rfl⟩)⟩

lemma Mirrors.exchange (h : Mirrors W b x) {i j : Label} (hi : i.val ≤ j.val) :
    Mirrors W b (Nine.exchange x i.val j.val) := by
  obtain ⟨e,he⟩ := h
  let u := Equiv.swap i j
  refine ⟨u.symm.trans e,fun v => ?_⟩
  rw [show mask (u.symm.trans e) v = (mask e v).image u by
    simp [mask,image_image,Function.comp_def]]
  exact swap_field hi (he v)

lemma Mirrors.perform (h : Mirrors W b x) (r k : ℕ) (hk : k ≤ 8) :
    Mirrors W b (Nine.perform r k x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nine.perform]
    let i : Label := ⟨k,by omega⟩
    let j := digit r (k+2)
    have h' := ih (by omega)
    unfold act
    split
    · rename_i he
      exact h'.exchange (i := i) (j := j) he
    rename_i he
    exact h'.exchange (i := j) (j := i) (le_of_not_ge he)

end RankCompetition.NR01.Odd.Nine
