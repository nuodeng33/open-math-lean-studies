module

public import LocalFlags.Ordinary

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset

variable {L ι : Type} [Field L] [CharZero L] [LinearOrder ι] [Fintype ι]
  {O : ValuationSubring L} {x : ι → L} {S : Directions L} {a j : ι}

lemma possible_nonzero (h : j ∈ choices O S x) : x j ≠ 0 := by
  obtain ⟨_,_,lead⟩ := choices_iff.mp h
  exact lead.nz

lemma scaled_options (hj : x j ≠ 0) :
    choices O S (fun i => x i/x j) ⊆ choices O S x := by
  intro i hi
  obtain ⟨B,e,lead⟩ := choices_iff.mp hi
  have nz : x i ≠ 0 := fun eq => lead.nz (by rw [eq,zero_div])
  have ratio (u : ι) : (x u/x j)/(x i/x j) = x u/x i := by field_simp
  refine choices_iff.mpr ⟨B,e,nz,fun u => ?_,fun u hu => ?_⟩
  · rw [←ratio]; exact lead.integral u
  rw [←ratio];exact lead.small u hu

omit [LinearOrder ι] [Fintype ι] in
lemma unscale_derivative (norm : x a = 1) (hj : x j ≠ 0)
    (d : Diff L) (kill : ∀ i, d (x i/x j) = 0) : ∀ i, d (x i) = 0 := by
  have inv : d (x j)⁻¹ = 0 := by simpa only [norm,one_div] using kill a
  intro i
  have eq := kill i
  rw [div_eq_mul_inv,d.leibniz,inv,smul_zero,zero_add] at eq
  exact (smul_eq_zero.mp eq).resolve_left (inv_ne_zero hj)

/-- A fixed nonzero coordinate allows one more choice than the
differential rank, even when that coordinate is not itself available. -/
theorem normalized_choices (norm : x a = 1) (O : ValuationSubring L) (S : Directions L) :
    variation S x+1 ≤ (choices O S x).card := by
  obtain ⟨j,lead⟩ := leading O (show ∃ i, x i ≠ 0 from ⟨a,norm.trans_ne one_ne_zero⟩)
  have hit : j ∈ choices O S x := choices_iff.mpr
    ⟨O,⟨fun _ hx => hx.1,fun _ hx => hx⟩,lead⟩
  let A := (choices O S x).erase j
  rw [←card_erase_add_one hit]
  apply Nat.add_le_add_right
  rw [←Fintype.card_coe A]
  refine variation_le S (axes x) (fun i : A => x i.val/x j) ?_
  intro d hd kill
  refine _root_.funext (unscale_derivative norm lead.nz d ?_)
  apply detect (x := fun i => x i/x j) (O := O) hd
  intro i hi
  rcases eq_or_ne i j with rfl|ne
  · rw [div_self lead.nz,d.map_one_eq_zero]
  exact kill ⟨i,mem_erase.mpr ⟨ne,scaled_options lead.nz hi⟩⟩

end
end MultiplicationBudget.LocalFlags
