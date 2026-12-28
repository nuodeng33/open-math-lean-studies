module

public import ProjectiveSections.Interpolate

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R} {O B : ValuationSubring K}

/-- The valuation is trivial on rational numbers. -/
def Rational (O : ValuationSubring K) := ∀ n : ℕ, 0 < n → (n:K) ∉ O.nonunits

lemma Rational.characteristic (h : Rational O) : CharZero (ResidueField O) := by
  constructor
  intro n m he
  have eq : residue O (n:O) = residue O (m:O) := by simpa using he
  have le (a b : ℕ) (ab : a < b) (e : residue O (a:O) = residue O (b:O)) : False := by
    have vanish : residue O ((b-a:ℕ):O) = 0 := by
      rw [Nat.cast_sub ab.le,map_sub,e,sub_self]
    apply h _ (Nat.sub_pos_of_lt ab)
    have small := ValuationSubring.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp vanish)
    simpa using small
  exact le_antisymm (le_of_not_gt fun lt => le _ _ lt eq.symm)
    (le_of_not_gt fun lt => le _ _ lt eq)

variable [CharZero K] {S : Directions K}

lemma Rational.preserve (h : Rational O) (ext : Above O S B) : Rational B := by
  intro n hn bad
  obtain ⟨nz,inv⟩ := unscale (h n hn)
  have fixed : Fixed S (n:K)⁻¹ := by
    intro d _
    rw [d.leibniz_inv,d.map_natCast,smul_zero]
  have wrong := small_mul (ext.into fixed inv) bad
  rw [inv_mul_cancel₀ nz] at wrong
  exact unit_survives B wrong

lemma maximal (O : ValuationSubring K) (S : Directions K) : (nullIdeal O S).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨unit_survives O,?_⟩
  intro J x _ h hx
  obtain ⟨nz,inv⟩ := unscale (O := O) (b := (x:K)) h
  let y : baseRing O S := ⟨(x:K)⁻¹,inv,fun d hd => by
    rw [d.leibniz_inv,x.property.2 d hd,smul_zero]⟩
  have eq : y*x = 1 := Subtype.ext (inv_mul_cancel₀ nz)
  rw [←eq]
  exact J.mul_mem_left _ hx

end
end MultiplicationBudget.ProjectiveSections
