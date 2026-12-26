module

public import RankCompetition.NR01.RefinedColor
public import RankCompetition.NR01.RefinedGray

/-!
For an edge of a binary Gray path and a third word, either two
coordinates outside both endpoints suffice, or the checksum
of the endpoint of matching parity separates the word.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

namespace Guard
variable (g : Gray 2 t)

def bits (g : Gray 2 t) (i : ℕ) : Finset (Fin t) := univ.filter fun a => g.word i a = 1

theorem recover {i j : ℕ} (hi : i < 2^t) (hj : j < 2^t) (he : bits g i = bits g j) :
    i = j := by
  apply g.inject _ hi _ hj
  funext a
  have h : g.word i a = 1 ↔ g.word j a = 1 := by
    simpa [bits] using (show a ∈ bits g i ↔ a ∈ bits g j by rw [he])
  exact (show ∀ x y : ZMod 2, (x=1 ↔ y=1) → x=y by decide) _ _ h

lemma one_step {i : ℕ} (hi : i+1 < 2^t) :
    ∃ a, ∀ b, b ≠ a → (b ∈ bits g i ↔ b ∈ bits g (i+1)) := by
  obtain ⟨a,ha⟩ := g.step _ hi
  exact ⟨a,fun b hb => by simp [bits,ha b hb]⟩

def pick (i : ℕ) (p : ZMod 2) : ℕ := if (i : ZMod 2) = p then i else i+1

theorem either_end (i : ℕ) (p : ZMod 2) : pick i p = i ∨ pick i p = i+1 := by
  unfold pick;split <;> simp

theorem right_end (i : ℕ) : pick i (↑(i+1 : ℕ)) = i+1 := by
  simp [pick]

theorem alternative {i j : ℕ} (hi : i+1 < 2^t) (hj : j < 2^t)
    (hx : j ≠ i) (hy : j ≠ i+1) :
    1 < (bits g j \ (bits g i ∪ bits g (i+1))).card ∨
      color (bits g j) ≠ color (bits g (pick i j)) := by
  by_cases he : color (bits g j) = color (bits g (pick i j))
  · left
    have hp := either_end i (j : ZMod 2)
    have hne : bits g j ≠ bits g (pick i j) :=
      fun e => (show j ≠ pick i j by omega) (recover g hj (by omega) e)
    have hv := far hne he
    obtain ⟨a,ha⟩ := one_step g hi
    let T := bits g j \ (bits g i ∪ bits g (i+1))
    have hs : bits g j \ bits g (pick i j) ⊆ insert a T := by
      intro b hb
      obtain ⟨hu,hw⟩ := mem_sdiff.mp hb
      by_cases hf : b = a
      · exact mem_insert.mpr (.inl hf)
      apply mem_insert_of_mem
      refine mem_sdiff.mpr ⟨hu,?_⟩
      rw [mem_union]
      have hm := ha b hf
      rcases hp with h|h <;> rw [h] at hw <;> tauto
    have ht := hv.trans_le (card_le_card hs)
    have hm := card_insert_le a T
    unfold T at ht hm
    omega
  exact .inr he

end Guard

end RankCompetition.NR01.Refined
