module

public import LogRank.SlotMixFee

/-! Explicit finite tables that force a high price for all full-table product masks. -/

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

open SlotBases SlotLetters SlotTable

theorem family_a (j : ℕ) : Family (SlotBases.a j) := by
  refine ⟨fun p i l => ?_,fun p q h i l => a_unbiased j p q i l h⟩
  rw [a_orthogonal]
  by_cases he : i = l <;> simp [he]

theorem family_b (j : ℕ) : Family (SlotBases.b j) := by
  refine ⟨fun p i l => ?_,fun p q h i l => b_unbiased j p q i l h⟩
  rw [b_orthogonal]
  by_cases he : i = l <;> simp [he]

abbrev Domain (n : ℕ) := Input (slots n) (Letter (4*n))
def exampleTable (n : ℕ) : Domain n → Domain n → Bool :=
  table (slots n) (H (4*n))

def limit (n : ℕ) := slots n * slots n * Fintype.card (SlotBases.D (4*n)) + 1

theorem rank_limit (n : ℕ) : (commMatrix (exampleTable n)).rank ≤ limit n :=
  SlotLetters.rank_le _ _

theorem hard (hn : 16 ≤ n) (hk : k ≤ letters n) :
    ¬ ProductRate.Cheap (exampleTable n) k := by
  rintro ⟨I,J,_,_,P,Q,hp,hq,hr,hs,hl⟩
  have h := lower (family_a (4*n)) (family_b (4*n))
    (Γ := √(Fintype.card (SlotBases.D (4*n)):ℝ)) (t := k)
    (by positivity) (by positivity) (SlotLetters.signal (4*n)) hp hq hr hs hl
    (slots_pos n) (by positivity) (log_ok hn) (scale_le hn) (enough hn hk)
  exact (below n hk).not_ge h

end LogRank.SlotMix
