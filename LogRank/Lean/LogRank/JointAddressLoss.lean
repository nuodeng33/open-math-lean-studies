module

public import LogRank.JointAddressForce

/-! Compare three observable thresholds. A menu and a single product test are both allowed to choose their rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def mono (f : X → Y → Bool) := sInf {b : ℕ | ¬ Mixed f b}

theorem short (f : X → Y → Bool) : ¬ Mixed f (detCommComplexity f+1) := by
  have h := computes_min f
  obtain ⟨R,_,S,_,hr,hs,_,w,hw⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^detCommComplexity f+2^detCommComplexity f)
      (h.covers false) (h.covers true) univ univ
  rw [card_univ,← Nat.mul_two,← pow_succ] at hr hs
  intro hm
  obtain ⟨x,hx,y,hy,he⟩ := hm R S hr hs (!w)
  have hh := (hw x hx y hy).symm.trans he
  cases w <;> contradiction

theorem mono_spec (f : X → Y → Bool) : ¬ Mixed f (mono f) :=
  Nat.sInf_mem (s := {b : ℕ | ¬ Mixed f b}) ⟨_,short f⟩

theorem mono_le (hf : ¬ Mixed f b) : mono f ≤ b :=
  Nat.sInf_le (s := {b : ℕ | ¬ Mixed f b}) hf

/-- The menu can be redesigned on each rectangle. -/
def localMenu (f : X → Y → Bool) (n : ℕ) (R : Finset (Side X n)) (S : Finset (Side Y n)) :=
  menuCost f (index (66*n)) R S (2^(2*n)) ((2:ℝ)^(2*n)) (2^(2*n))

def falls (f : X → Y → Bool) (n b : ℕ) :=
  ∃ (R : Finset (Side X n)) (S : Finset (Side Y n)),
    Fintype.card (Side X n) ≤ 2^b*R.card ∧ Fintype.card (Side Y n) ≤ 2^b*S.card ∧
      localMenu f n R S ≤ 1/2

def clears (f : X → Y → Bool) (n b : ℕ) :=
  ∃ (R : Finset (Side X n)) (S : Finset (Side Y n)),
    Fintype.card (Side X n) ≤ 2^b*R.card ∧ Fintype.card (Side Y n) ≤ 2^b*S.card ∧
      localMenu f n R S = 0 ∧ ProductRate.Cheap (block (amplify f n) R S) (2^(4*n)) ∧
        ∃ a : Policy ↥R ↥S (2^(2*n)),
          (fun i j => Paths.signed (block (amplify f n) R S) i j) ∈ attainable ((2:ℝ)^(2*n)) a ∧
          targets f (index (66*n)) R S ⊆ attainable ((2:ℝ)^(2*n)) a

theorem Gap.no_fall (h : Gap f n b) : ¬ falls f n b := by
  rintro ⟨R,S,hR,hS,he⟩
  exact (h R S hR hS).2.2.2.not_ge he

end LogRank.JointAddress
