module

public import LogRank.JointAddressBudget

/-! Explicit jointly addressed tables. Every admissible large subrectangle withstands a half-unit error on the sign scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

abbrev BaseRow (h : ℕ) := ParityGrid.Word h (ParityGrid.letters h)
abbrev BaseCol (h : ℕ) := FourTree.Label h (ParityGrid.letters h)
abbrev Row (n h : ℕ) := RelayCost.Input (BaseRow h) (66*n) (132*n)
abbrev Col (n h : ℕ) := RelayCost.Input (BaseCol h) (66*n) (132*n)

def index (s : ℕ) : (Fin s → Bool) ≃ Fin (2^s) := Fintype.equivFinOfCardEq (by simp)

def exampleTable (n h : ℕ) : Row n h → Col n h → Bool :=
  RelayCost.table (ParityGrid.table h) (66*n) (132*n) (index _)

/-- Both masks may be chosen afresh after restricting the inputs. The
approximant is any real table with an admissible factorization. -/
def Resists [Fintype X] [Fintype Y] (f : X → Y → Bool) (k b : ℕ) : Prop :=
  ∀ (R : Finset X) (S : Finset Y), Fintype.card X ≤ 2^b*R.card →
    Fintype.card Y ≤ 2^b*S.card →
    ∀ (p : Policy ↥R ↥S k) (F : ↥R → ↥S → ℝ), F ∈ attainable k p →
      ∃ i j, 1/2 < |Paths.signed (block f R S) i j - F i j|

theorem resist (hn : 8 ≤ n) (hh : 1 ≤ h) (hx : h ≤ n)
    (hk : k ≤ 2^(4*n)) : Resists (exampleTable n h) k (loss n h) := by
  let _ : Nonempty (Fin (ParityGrid.letters h)) := ⟨⟨0,ParityGrid.letters_pos h⟩⟩
  intro R S hR hS p F hF
  by_contra! hd
  have h₀ : 1 ≤ n := by omega
  have hs := robust (z := index (66*n)) (of_moment (side_lower hh)
    (ParityGrid.side_even h) (ParityGrid.price_upper h)) h₀ le_rfl
    (loss_succ h₀ h).le (allowed hn hh hx hk) hR hS p.unitP p.unitQ p.boundP p.boundQ
    (Nat.cast_nonneg k) hF (by norm_num : (0:ℝ) ≤ 1/2) hd
  rw [size_bits] at hs
  exact (price_gap h₀ hk).not_ge hs

end LogRank.JointAddress
