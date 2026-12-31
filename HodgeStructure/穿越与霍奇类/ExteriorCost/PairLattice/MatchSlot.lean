import MatchPrime
import Mathlib.Data.Fintype.Prod

noncomputable section

namespace PairLattice

variable {ι F V : Type*} [LinearOrder ι] [Field F]

abbrev Starts (p : Match ι) := {i : ι // i < p.val i}

def point (p : Match ι) (u : Starts p × Bool) : ι :=
  if u.2 then p.val u.1.val else u.1.val

theorem corners (p : Match ι) : Function.Injective (point p) := by
  rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ eq
  cases i <;> cases j <;> simp only [point,Bool.false_eq_true,↓reduceIte] at eq
  · subst b; rfl
  · subst a
    rw [p.property b] at ha
    exact (lt_asymm ha hb).elim
  · subst b
    rw [p.property a] at hb
    exact (lt_asymm ha hb).elim
  · have eq' := p.property.injective eq
    subst b; rfl

theorem label [Fintype ι] (p : Match ι) (h : Fintype.card ι ≤ 20) :
    Nonempty (Starts p ↪ Fin 10) := by
  have hj := Fintype.card_le_of_injective _ (corners p)
  rw [Fintype.card_prod,Fintype.card_bool] at hj
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  omega

def index {p : Match ι} (i : ι) (h : p.val i ≠ i) : Starts p :=
  if t : i < p.val i then ⟨i,t⟩
  else ⟨p.val i, by rw [p.property i]; exact lt_of_le_of_ne (le_of_not_gt t) h⟩

theorem pair_eq {p : Match ι} {i j : ι} (hi : p.val i ≠ i) (hj : p.val j ≠ j)
    (hlt : i < j) :
    index (p:=p) i hi = index (p:=p) j hj ↔ p.val i = j := by
  constructor
  · intro h
    have e := congrArg Subtype.val h
    unfold index at e
    split at e <;> split at e <;> simp only at e
    · exact (ne_of_lt hlt e).elim
    · exact (congrArg p.val e).trans (p.property _)
    · exact e
    · exact (ne_of_lt hlt (p.property.injective e)).elim
  · intro h
    subst j
    have hn : ¬ p.val i < p.val (p.val i) := by rw [p.property]; exact not_lt_of_ge hlt.le
    apply Subtype.ext
    simp only [index,dite_eq_left hlt,dite_eq_right hn]
    exact (p.property i).symm

end PairLattice
