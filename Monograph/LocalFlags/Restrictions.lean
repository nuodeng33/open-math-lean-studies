module

public import LocalFlags.ChoiceRank

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Module Finset

variable {L : Type} [Field L] [CharZero L] {D : Finset ℕ}
  {f g : L[X]} {w : D → ℕ → L} {S : Directions L} {a b : D} {z m : ℕ}

def freeze (S : Directions L) (x : D → L) (A : Finset D) :=
  S ⊓ (axes (fun i : A => x i.val)).ker

lemma split (S : Directions L) (x : D → L) (A : Finset D) :
    variation S x ≤ A.card + variation (freeze S x A) x := by
  let v := fun i : A => x i.val
  have first : variation S v ≤ A.card :=
    (variation_le S (axes v) v (fun _ _ eq => _root_.funext eq)).trans_eq
      (Fintype.card_coe _)
  have le : variation S x ≤ joint S v x := by
    apply image_le
    intro d _ eq
    exact congrArg Prod.snd eq
  rw [joint_eq] at le
  exact le.trans (Nat.add_le_add_right first _)

def fixedRows (D : Finset ℕ) (a b : D) (z : ℕ) :=
  ((usable D a.val b.val z) \ (upto D (threshold a.val b.val z))).erase b

def tailDirections (S : Directions L) (D : Finset ℕ) (f g : L[X]) (a b : D) (z : ℕ) :=
  freeze (remnant S D f) (coordinates D g) (fixedRows D a b z)

theorem Data.frozen (h : Data S w a b z f g)
    {d : Diff L} (hd : d ∈ tailDirections S D f g a b z)
    {i : D} (high : threshold a.val b.val z < i.val) :
    d (coordinates D g i) = 0 := by
  by_contra bad
  have nz : vary d g ≠ 0 := fun e => bad (by rw [coordinates,←coeff_vary,e,coeff_zero])
  have row : i.val ≤ (vary d g).natDegree := le_natDegree_of_ne_zero
    (by rw [coeff_vary]; exact bad)
  obtain ⟨j,hj,eq,ne⟩ := h.allowed_degree hd.1 nz
  have mark : j ∈ fixedRows D a b z := by
    apply mem_erase.mpr
    refine ⟨ne,mem_sdiff.mpr ⟨hj,?_⟩⟩
    rw [upto_iff]
    omega
  have shut : d (coordinates D g j) = 0 := congrFun hd.2 ⟨j,mark⟩
  have live : (vary d g).coeff (vary d g).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  exact live (by rw [eq,coeff_vary];exact shut)

theorem Data.tail_cost (h : Data S w a b z f g) (ne : threshold a.val b.val z < b.val) :
    (fixedRows D a b z).card + (upto D (threshold a.val b.val z)).card + 1 =
      (usable D a.val b.val z).card := by
  have here : b ∈ usable D a.val b.val z \ upto D (threshold a.val b.val z) :=
    mem_sdiff.mpr ⟨h.second_present,fun hb => ne.not_ge (upto_iff.mp hb)⟩
  rw [fixedRows,add_right_comm,card_erase_add_one here,card_sdiff_add_card_eq_card low_allowed]

end
end MultiplicationBudget.LocalFlags
