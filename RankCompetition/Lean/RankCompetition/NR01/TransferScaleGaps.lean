module

public import RankCompetition.NR01.TransferScaleClosure

/-! Obstructions to support closure must recur within each
cell, and for each incomplete term they occupy every live row
or every live column of that term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {P : Pattern n r} {i j : Fin n} {l : Fin r}

def Gap (P : Pattern n r) (i : Fin n) (l : Fin r) (j : Fin n) := ¬Known P i l j

lemma Gap.present (h : Gap P i l j) : P i l j :=
  Classical.byContradiction fun he => h (.absent he)

lemma Gap.repeat (h : Gap P i l j) : ∃ m, m ≠ l ∧ Gap P i m j := by
  by_contra! hh
  exact h (.fill fun m hm => not_not.mp (hh m hm))

lemma Gap.equal (h : Gap P i l j) (hrow : ∃ a, P a l j ∧ ∀ y, Known P a l y)
    (hcol : ∃ b, P i l b ∧ ∀ x, Known P x l b)
    (ht : ∀ a b, P a l j → P i l b → P a l b) : False := by
  obtain ⟨a,ha,ha'⟩ := hrow
  obtain ⟨b,hb,hb'⟩ := hcol
  exact h (.ratio (ht a b ha hb) (hb' _) (ha' _) (ha' _))

lemma Gap.project (h : Gap P i l j)
    (ht : ∀ a b c d, P a l b → P c l d → P a l d) :
    (∀ a b, P a l b → ∃ y, Gap P a l y) ∨
    (∀ a b, P a l b → ∃ x, Gap P x l b) := by
  by_contra! hh
  obtain ⟨⟨a,b,h₁,h₂⟩,⟨c,d,h₃,h₄⟩⟩ := hh
  exact h.equal ⟨a,ht _ _ _ _ h₁ h.present,fun y => not_not.mp (h₂ y)⟩
    ⟨d,ht _ _ _ _ h.present h₃,fun x => not_not.mp (h₄ x)⟩
    (fun _ _ => ht _ _ _ _)

lemma Entries.project {X : Table n r} (hx : Entries X)
    (h : Gap (pattern X) i l j) :
    (∀ a b, X a l b ≠ 0 → ∃ y, Gap (pattern X) a l y) ∨
    (∀ a b, X a l b ≠ 0 → ∃ x, Gap (pattern X) x l b) := by
  refine h.project fun a b c d ha hc => ?_
  have ht := mul_ne_zero (show X a l b ≠ 0 from ha) (show X c l d ≠ 0 from hc)
  rw [hx.rank] at ht
  exact (mul_ne_zero_iff.mp ht).1

end RankCompetition.NR01.Transfer.Scale
