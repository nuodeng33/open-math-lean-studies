module

public import LogRank.AbundantThin

/-! One clean rectangle works simultaneously for all subsequent dense label subfamilies and all allowed dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype Y] [Nonempty Y] {U : Finset X} {V : Finset Y}

theorem common (hu : U.card ≤ 8*t*l)
    (hg : ∀ y, 2^(8*l)*(group f U y).card ≤ Fintype.card Y)
    (hv : Fintype.card Y ≤ 2^q*V.card)
    (hq : q+2*l+2 ≤ 8*l) (hd : (4+height t)*d ≤ l) :
    ∃ D ⊆ U, D.card = d ∧ Thick f V (2^(q+2*l+2)) D := by
  by_contra! hn
  have hh := thin hg (Nat.pow_le_pow_right (by decide) hq) hn
  have hp : 0 < 2^(2*l)*Fintype.card Y := Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos
  have hx := short hu hd
  have he : 4*(2^(2*l)*Fintype.card Y) ≤ 2*(2^(2*l)*Fintype.card Y) := by
    calc
      _ ≤ 4*(2^(2*l)*(2^q*V.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
      _ = 2^(q+2*l+2)*V.card := by rw [pow_add,pow_add];ring
      _ ≤ _ := hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx))
  omega

variable [Fintype X] [Nonempty X]

theorem Balanced.frequent (h : Balanced f (2^(8*l)) t) (ht : 0 < t)
    (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y) :
    ∃ (U : Finset X) (V : Finset Y),
      U.card ≤ 8*t*l ∧ Fintype.card Y ≤ 2^(l+1)*V.card ∧
      (∀ i ∈ U, ∀ y ∈ V, E i y = 0) ∧
      ∀ (W : Finset Y) (_ : W ⊆ V) (q d : ℕ), Fintype.card Y ≤ 2^q*W.card →
        q+2*l+2 ≤ 8*l → (4+height t)*d ≤ l →
        ∃ D ⊆ U, D.card = d ∧ Thick f W (2^(q+2*l+2)) D := by
  obtain ⟨U,V,hu,hv,hc,hg⟩ := h.window ht he
  exact ⟨U,V,hu,hv,hc,fun _ _ _ _ => common hu hg⟩

end LogRank.Abundant
