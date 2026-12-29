module

public import LogRank.SlotMoveWalsh

/-! High mean Gram agreements on two sides force the price of a Hadamard subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

open PairLaw
variable [Fintype X] [Nonempty X] [Fintype I] [Fintype J]
  {F : X → X → ℝ} {P : Matrix X I ℝ} {Q : Matrix X J ℝ}

def agreement (P : Matrix X I ℝ) := mean (fun i => mean (fun j => P i ⬝ᵥ P j))

theorem witness (P : Matrix X I ℝ) :
    ∃ x : X, agreement P ≤ mean (fun i => P x ⬝ᵥ P i) := by
  obtain ⟨x,_,h⟩ := exists_max_image univ (fun x => mean (fun i => P x ⬝ᵥ P i)) univ_nonempty
  exact ⟨x,PairLaw.cap fun i => h i (mem_univ i)⟩

theorem score {Z : Type} [Fintype Z] (A B : Matrix X Z ℝ) (l z : X → ℝ)
    (hf : ∀ i y, (F i y)^2 = 1)
    (he : ∀ i y, A i ⬝ᵥ B y = F i y * z y * l i) :
    (∑ i, ∑ y, F i y * (A i ⬝ᵥ B y)) =
      (Fintype.card X:ℝ)^2 * (mean l * mean z) := by
  have hh (i y : X) : F i y * (A i ⬝ᵥ B y) = l i * z y := by
    rw [he,← mul_assoc,← mul_assoc,← sq,hf,one_mul,mul_comm]
  simp only [hh,← Finset.mul_sum,← Finset.sum_mul]
  rw [PairLaw.sum_eq l,PairLaw.sum_eq z]
  ring

theorem Walsh.price (hw : Walsh F) (hf : ∀ i y, (F i y)^2 = 1) (ht : 0 ≤ t)
    (hl : Lift F P Q t) (hp : 0 ≤ agreement P) (hq : 0 ≤ agreement Q) :
    √(Fintype.card X:ℝ) * (agreement P * agreement Q) ≤ t := by
  obtain ⟨Z,_,A,B,hA,hB,he⟩ := hl
  obtain ⟨x,hx⟩ := witness P
  obtain ⟨j,hj⟩ := witness Q
  let L := Matrix.of fun i => A i j
  let R := Matrix.of fun y => B y x
  have hm := hw.test (L := L) (R := R) ht (fun i => hA i j) (fun y => hB y x)
  rw [score L R (fun i => P x ⬝ᵥ P i) (fun y => Q j ⬝ᵥ Q y) hf
    (fun i y => he i y j x)] at hm
  have hd : 0 < (Fintype.card X:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hd (sqrt_pos.mpr hd))
  rw [← mul_assoc, mul_assoc (Fintype.card X:ℝ),mul_self_sqrt hd.le,← sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hj hq (hp.trans hx))
    (sq_nonneg _)).trans hm

end LogRank.SlotMove
