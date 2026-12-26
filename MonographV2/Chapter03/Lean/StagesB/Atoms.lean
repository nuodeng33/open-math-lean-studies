module

public import StagesB.Expand
public import StagesB.Parity

/-! Basic variables of the four classes in the same order as the affine source. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R] (x : Labels R)

def tag (a : R) (n : ℕ) : Two R := C (C a * X^((n/2)%2))*X^(n%2)

lemma tag_label (i : Fin 31) : weighted x i = tag (x i) (color i) := rfl

lemma tag_zero (a : R) : jet (C (tag a 0)) = quad (C a) 0 0 0 := by
  rw [jet_C,inject_eq,tag]
  norm_num [coeff_X_pow,coeff_C]

lemma tag_one (a : R) : jet (C (tag a 1)) = quad 0 (C a) 0 0 := by
  rw [jet_C,inject_eq,tag]
  norm_num [coeff_X_pow,coeff_C,coeff_X]

lemma tag_two (a : R) : jet (C (tag a 2)) = quad 0 0 (C a) 0 := by
  rw [jet_C,inject_eq,tag]
  norm_num [coeff_X_pow,coeff_C,coeff_X]

lemma tag_three (a : R) : jet (C (tag a 3)) = quad 0 0 0 (C a) := by
  rw [jet_C,inject_eq,tag]
  norm_num [coeff_X_pow,coeff_C,coeff_X]

lemma seventh_tag : seventh (weighted x) = tag (seventh x) 3 := by
  have h₂₉ : weighted x 29 = tag (x 29) 3 := rfl
  have h₂₁ : weighted x 21 = tag (x 21) 2 := rfl
  have h₁₅ : weighted x 15 = tag (x 15) 1 := rfl
  have h₁₃ : weighted x 13 = tag (x 13) 1 := rfl
  have h₂₃ : weighted x 23 = tag (x 23) 2 := rfl
  rw [seventh,h₂₉,h₂₁,h₁₅,h₁₃,h₂₃,seventh]
  norm_num only [tag,map_add,map_sub,map_mul,map_ofNat,map_one,pow_zero,pow_one,mul_one]
  ring

lemma constant_embed (p : R[X]) : embed p = quad p 0 0 0 := rfl

lemma lifted (j : ℕ) : jet (X^j : (Two R)[X]) = quad (X^j) 0 0 0 := by
  rw [map_pow,jet_X,←map_pow,constant_embed]

end
end MultiplicationBudget.StagesB
