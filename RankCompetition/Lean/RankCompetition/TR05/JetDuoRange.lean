module

public import RankCompetition.TR05.JetDuoArithmetic

/-!
A floor-free criterion. It includes every fixed aspect ratio once the sides are sufficiently large.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}

theorem scale (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hm : 100*c^2 ≤ a^2*b) (hu : a*b < (q+1)*(a+b+c-2)) : 4*(a+b-2) ≤ (q-2)^2 := by
  have h₁ : 100 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < a) _ : 0 < a^2)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hab.trans hbc) _)).trans hm
  have h₂ : 100*b < 9*(q+1)^2 := by
    have hx : a*b < (q+1)*(3*c) :=
      lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (by omega))
    have ht := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    refine Nat.lt_of_mul_lt_mul_right (show (100*b)*c^2 < (9*(q+1)^2)*c^2 from ?_)
    nlinarith only [ht,Nat.mul_le_mul_right b hm]
  have h₃ : 33 ≤ q := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : q+1 ≤ 33) 2
    omega
  have h₄ := Nat.pow_le_pow_left (by omega : 9*(q+1) ≤ 10*(q-2)) 2
  nlinarith only [h₂,h₄,Nat.sub_le (a+b) 2,hab]

theorem range (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hm : 100*c^2 ≤ a^2*b) :
    4*(a+b-2) ≤ (a*b*c/(a+b+c-2)/c-2)^2 := by
  apply scale ha hab hbc hm
  rw [Nat.div_div_eq_div_mul]
  have he : a*b*c/( (a+b+c-2)*c) = a*b/(a+b+c-2) := by
    rw [Nat.mul_div_mul_right _ _ (by omega : 0<c)]
  rw [he,mul_comm _ (a+b+c-2)]
  have hx := Nat.mod_lt (a*b) (show 0 < a+b+c-2 by omega)
  rw [Nat.mul_succ]
  have := Nat.mod_add_div (a*b) (a+b+c-2)
  omega

end RankCompetition.TR05.Jet.Duo
