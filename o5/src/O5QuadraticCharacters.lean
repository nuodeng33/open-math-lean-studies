module

public import O5ActualProjection

@[expose] public section

/-! Exact character arithmetic for the one-neuron quadratic-activation
support witness in §4. The selected union is closed under conjugation;
the complex character sum has zero imaginary part and zero mean. -/
open Set Finset
open scoped InnerProductSpace
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def conjugateSpecies : Species G ≃ Species G where
  toFun i := ⟨star i.val,conjugate_mem i.2⟩
  invFun i := ⟨star i.val,conjugate_mem i.2⟩
  left_inv i := Subtype.ext (star_star i.val)
  right_inv i := Subtype.ext (star_star i.val)

@[simp] theorem label_conjugate (i : Species G) :
    labelOf G (conjugateSpecies i) = labelOf G i :=
  Subtype.ext (paired_star i.val)

theorem sum_species_zero (i : Species G) : ∑ c, i.val c = 0 := by
  classical
  obtain ⟨⟨V,hV,hE⟩,hne⟩ := (chars_iff G i.val).mp i.2
  obtain ⟨W,hW,hW1⟩ := trivial_character (G:=G)
  have h := charpair_characters V W
  rw [hE,hW1,if_neg hne] at h
  simp only [charPair,Pi.one_apply,mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

theorem orthogonal_character_sum (i j : Species G) :
    (∑ c, star (i.val c) * j.val c) =
      (Fintype.card G : ℂ) * (if i = j then (1:ℂ) else 0) := by
  have H := orthonormal_iff_ite.mp (tensor_is_orthonormal (G:=G)) i j
  simp only [Function.comp_apply,tensor_inner] at H
  exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp H

def selected (S : Finset (Key G)) : Finset (Species G) :=
  Finset.univ.filter fun i => labelOf G i ∈ S

def sumChar (S : Finset (Key G)) (c : G) : ℂ :=
  ∑ i ∈ selected S, i.val c

theorem sumChar_star (S : Finset (Key G)) (c : G) : star (sumChar S c) = sumChar S c := by
  classical
  simp only [sumChar,star_sum,selected,Finset.sum_filter]
  symm
  refine Fintype.sum_equiv conjugateSpecies _ _ ?_
  intro i
  rw [label_conjugate]
  split_ifs <;> simp [conjugateSpecies]

def witnessReadout (S : Finset (Key G)) : G → ℝ := fun c => (sumChar S c).re

theorem readout_is_complex_sum (S : Finset (Key G)) (c : G) :
    (witnessReadout S c : ℂ) = sumChar S c := by
  rw [witnessReadout]
  exact Complex.conj_eq_iff_re.mp (sumChar_star S c)

theorem readout_zero_mean (S : Finset (Key G)) : ∑ c, witnessReadout S c = 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,readout_is_complex_sum,Complex.ofReal_zero,sumChar]
  rw [Finset.sum_comm]
  simp only [sum_species_zero,Finset.sum_const_zero]

theorem readout_character_pairing (S : Finset (Key G)) (j : Species G) :
    (∑ c, (witnessReadout S c : ℂ) * star (j.val c)) =
      (Fintype.card G : ℂ) * if j ∈ selected S then 1 else 0 := by
  classical
  simp only [readout_is_complex_sum,sumChar,Finset.sum_mul]
  rw [Finset.sum_comm]
  have H (i : Species G) : (∑ c, i.val c * star (j.val c)) =
      (Fintype.card G : ℂ)*(if j=i then 1 else 0) := by
    simpa only [mul_comm] using orthogonal_character_sum j i
  simp_rw [H, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_ite_eq]

theorem readout_square_sum (S : Finset (Key G)) :
    (∑ c, witnessReadout S c^2) = (Fintype.card G : ℝ) * (selected S).card := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have h (c : G) : (witnessReadout S c : ℂ)^2 =
      (witnessReadout S c : ℂ) * ∑ j ∈ selected S, star (j.val c) := by
    rw [pow_two, ← star_sum,← sumChar, sumChar_star,readout_is_complex_sum]
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [readout_character_pairing]
  rw [Finset.sum_congr (g:=fun _ => (Fintype.card G : ℂ)) rfl (fun j hj => by simp [hj]),
    Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.readout_is_complex_sum
#print axioms MAIS.O5Regular.readout_character_pairing
#print axioms MAIS.O5Regular.readout_square_sum
