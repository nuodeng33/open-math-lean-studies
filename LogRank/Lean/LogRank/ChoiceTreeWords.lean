module

public import LogRank.ChoiceCore
public import LogRank.JointAddressOnce

/-! Separate and reassemble the first position of a retained word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

def separate (U : Finset (W X (s+1))) : Finset (X × W X s) :=
  U.map (Fin.consEquiv (fun _ => X)).symm.toEmbedding

omit [Nonempty X] in
theorem recombine {U : Finset (W X (s+1))} {i : X} {x : W X s}
    (hx : x ∈ sectionAt (separate U) i) : Fin.cons i x ∈ U := by
  have h : (i,x) ∈ separate U := in_section hx
  obtain ⟨w,hw,he⟩ := mem_map.mp h
  let e : X × W X s ≃ W X (s+1) := Fin.consEquiv (fun _ => X)
  change e (i,x) ∈ U
  change e.symm w = (i,x) at he
  rwa [← he,Equiv.apply_symm_apply]

omit [Nonempty X] in
theorem same_size {U : Finset (W X (s+1))}
    (hu : Fintype.card (W X (s+1)) ≤ 2^b*U.card) :
    Fintype.card (X × W X s) ≤ 2^b*(separate U).card := by
  rw [separate,card_map,Fintype.card_congr (Fin.consEquiv (fun _ : Fin (s+1) => X))]
  exact hu

omit [Nonempty X] in
theorem empty_word {U : Finset (W X 0)}
    (hu : Fintype.card (W X 0) ≤ 2^b*U.card) (x : W X 0) : x ∈ U := by
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  rwa [Subsingleton.elim x u]

end LogRank.ChoiceTree
