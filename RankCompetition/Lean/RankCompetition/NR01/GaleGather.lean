module

public import RankCompetition.NR01.GaleCarry

/-!
Select one bit from each field. A modulus one less than a
power of two places the selected bits at consecutive positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

theorem rep_lt (hw : 0 < w) : rep w t < 2^(w*t) :=
  by rw [rep_eq]; exact vec_lt (f:=fun _ => 1) (fun _ _ => one_lt_pow₀ (by decide) hw.ne')

theorem get_rep (hw : 0 < w) (hj : j < t) : get w (rep w t) j = 1 :=
  by rw [rep_eq]; exact get_vec (f:=fun _ => 1) (fun _ _ => one_lt_pow₀ (by decide) hw.ne') hj

theorem get_one (w x i : ℕ) (hw : 0 < w) :
    get w x i % 2 = get 1 x (w*i) := by
  unfold get
  rw [pow_one,one_mul,Nat.mod_mod_of_dvd _ (dvd_pow_self _ hw.ne')]

theorem one_bit (x i : ℕ) : (get 1 x i == 1) = x.testBit i := by
  rw [Bool.eq_iff_iff];simp [get,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]

theorem mark_word (hw : 0 < w) (t x : ℕ) :
    (x &&& rep w t) = vec w t (fun i => get 1 x (w*i)) := by
  have hf (i : ℕ) (_ : i < t) : get 1 x (w*i) < 2^w :=
    (get_lt 1 _ _).trans_le (Nat.pow_le_pow_right (by decide) hw)
  apply get_eq (Nat.and_le_right.trans_lt (rep_lt hw)) (vec_lt hf) _ hw
  intro i hi
  rw [get_vec hf hi,get_and,get_rep hw hi,Nat.and_one_is_mod,get_one _ _ _ hw]

theorem vec_modEq (hw : 1 ≤ w) (f : ℕ → ℕ) (t : ℕ) :
    vec w t f ≡ vec 1 t f [MOD 2^(w-1)-1] := by
  have hp : 0 < 2^(w-1) := by positivity
  have h₁ : 2^(w-1) ≡ 1 [MOD 2^(w-1)-1] := by
    unfold Nat.ModEq
    conv_lhs =>
      lhs
      rw [← Nat.sub_add_cancel hp]
    rw [Nat.add_mod_left]
  have he : 2^w ≡ (2:ℕ)^1 [MOD 2^(w-1)-1] := by
    have h := h₁.mul_right 2
    rw [← pow_succ,Nat.sub_add_cancel hw,one_mul] at h
    exact h
  induction t generalizing f with
  | zero => exact Nat.ModEq.refl 0
  | succ t ih =>
    rw [step,step]
    exact (he.mul (ih _)).add_left _

def gather (w t x : ℕ) := (x &&& rep w t) % (2^(w-1)-1)

theorem gather_eq (hw : t+2 ≤ w) (x : ℕ) :
    gather w t x = vec 1 t (fun i => get 1 x (w*i)) := by
  have hw' : 0 < w := by omega
  rw [gather,mark_word hw']
  refine Eq.trans (vec_modEq hw' (fun i => get 1 x (w*i)) t) (Nat.mod_eq_of_lt ?_)
  have hh := vec_lt (w:=1) (t:=t) (f:=fun i => get 1 x (w*i))
    (fun _ _ => get_lt _ _ _)
  rw [one_mul] at hh
  have he : 2^t < (2:ℕ)^(w-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem gather_bit (hw : t+2 ≤ w) (hj : j < t) (x : ℕ) :
    (gather w t x).testBit j = x.testBit (w*j) := by
  rw [← one_bit, gather_eq hw, get_vec (fun _ _ => get_lt _ _ _) hj,one_bit]

end Bits

end RankCompetition.NR01.Gale
