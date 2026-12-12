import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionSixthPacket

variable {K : Type*} [Field K] [CharZero K]

def P (e w L : K) := (5920*e^2 + 480*e*w + 9*w^2)/360 + L*w
def Q (e w L : K) := (9200*e^2 + 1120*e*w + 33*w^2)/600 - L*w

theorem first_sum (e w L : K) :
    P e w L + Q e w L = 16/1800*(55*e + 3*w)*(65*e + 3*w) := by
  unfold P Q
  ring

theorem first_split {e w L : K} (hp : P e w L = 0) (hq : Q e w L = 0) (hw : w ≠ 0) :
    e ≠ 0 ∧ L ≠ 0 ∧ (55*e + 3*w = 0 ∨ 65*e + 3*w = 0) := by
  have hs := first_sum e w L
  rw [hp, hq, add_zero, mul_assoc] at hs
  have hd := mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  have he : e ≠ 0 := by
    intro hz
    have h3 : 3*w = 0 := by simpa [hz] using hd
    exact mul_ne_zero (by norm_num) hw h3
  refine ⟨he, ?_, hd⟩
  intro hz
  subst L
  unfold P at hp
  apply pow_ne_zero 2 he
  rcases hd with h | h
  · linear_combination (360*hp - (3*w + 105*e)*h)/145
  · linear_combination ((3*w + 95*e)*h - 360*hp)/255

def a (e V : K) := 2*e/3 - 7*V/5
def P' (a e w L : K) := 40*a^2 - 4*e^2/3 + L*w
def Q' (a e w L : K) := 88*a^2 - 128*a*e/3 + 14*e^2/3 - L*w

theorem second_sum (a e w L : K) :
    P' a e w L + Q' a e w L = 2/3*(8*a - e)*(24*a - 5*e) := by
  unfold P' Q'
  ring

theorem second_split {e w L V : K}
    (hp : P' (a e V) e w L = 0) (hq : Q' (a e V) e w L = 0) (hv : V ≠ 0) :
    e ≠ 0 ∧ w ≠ 0 := by
  have hs := second_sum (a e V) e w L
  rw [hp, hq, add_zero, mul_assoc] at hs
  have hd := mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  have he : e ≠ 0 := by
    intro hz
    apply hv
    unfold a at hd
    rcases hd with h | h
    · linear_combination (65*hz - 15*h)/168
    · linear_combination (55*hz - 5*h)/168
  refine ⟨he, ?_⟩
  intro hz
  subst w
  unfold P' at hp
  apply pow_ne_zero 2 he
  rcases hd with h | h
  · linear_combination (15*(8*a e V + e)*h - 24*hp)/17
  · linear_combination (72*hp - 5*(24*a e V + 5*e)*h)/29

theorem packet_count : (2*3 + 2*15)/3 = (12 : ℕ) := by norm_num

theorem packet_even : Even (12 : ℕ) := by
  refine ⟨6, ?_⟩
  norm_num

#print axioms first_sum
#print axioms first_split
#print axioms second_sum
#print axioms second_split
#print axioms packet_count
#print axioms packet_even

end MF25.ReflectionSixthPacket
