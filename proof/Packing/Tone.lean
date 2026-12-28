module

public import Packing.Average

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N] {a b : ℕ}

def root (t : ZMod N) : ℂ := ZMod.stdAddChar t

def tone (N : ℕ) [NeZero N] (a b : ℕ) (t : ZMod N) : ℂ :=
  root t ^ a * conj (root t ^ b)

lemma unit_root (t : ZMod N) : ‖root t‖ = 1 := Circle.norm_coe _

lemma unit_power (t : ZMod N) (a : ℕ) : ‖root t ^ a‖ = 1 := by
  rw [norm_pow,unit_root,one_pow]

lemma root_power (t : ZMod N) (a : ℕ) :
    root t ^ a = ZMod.stdAddChar (t*(a:ZMod N)) := by
  rw [root,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]

lemma tone_value (t : ZMod N) (a b : ℕ) :
    tone N a b t = ZMod.stdAddChar (t*((a:ZMod N)-(b:ZMod N))) := by
  rw [tone,←Complex.inv_eq_conj (unit_power t b),root_power,root_power,mul_sub,sub_eq_add_neg,
    AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]

lemma tone_mul (N : ℕ) [NeZero N] (a b c d : ℕ) :
    tone N a b * tone N c d = tone N (a+c) (b+d) := by
  ext t
  simp only [Pi.mul_apply,tone,pow_add,map_mul]
  ring

lemma tone_pow (N : ℕ) [NeZero N] (a b k : ℕ) :
    tone N a b ^ k = tone N (a*k) (b*k) := by
  ext t
  simp only [Pi.pow_apply,tone,mul_pow,pow_mul,map_pow]

lemma tone_average (N : ℕ) [NeZero N] (a b : ℕ) :
    (𝔼 t, tone N a b t) = if (a:ZMod N)=b then 1 else 0 := by
  simp only [Fintype.expect_eq_sum_div_card,tone_value,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),sub_eq_zero]
  have nonzero : (Fintype.card (ZMod N):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split
  · exact div_self nonzero
  rw [Nat.cast_zero,zero_div]

lemma orthogonality (ha : a < N) (hb : b < N) :
    (𝔼 t, tone N a b t) = if a=b then 1 else 0 := by
  have eq : (a:ZMod N)=b ↔ a=b := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h
  rw [tone_average]
  simp only [eq]

end
end MultiplicationBudget.Packing
