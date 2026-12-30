import TideLift

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def energy (x : Vec n) : ℚ := ∑ i, (x i)^2
def dot (x y : Vec n) : ℚ := ∑ i, x i*y i

theorem energy_pos (x : Vec n) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

theorem dot_shift (x : Vec n) (s : ZMod n) : dot x (shift s x) = dot x (shift (-s) x) := by
  have h := Equiv.sum_comp (Equiv.addRight s) (fun i => x i * x (i + -s))
  unfold dot
  rw [show (∑ i, x i * shift (-s) x i) = _ from h.symm]
  exact sum_congr rfl (fun i _ => by simp [shift,mul_comm])

theorem dot_wave (x : Vec n) : dot x (wave x) = 0 := by
  simp only [dot,wave,Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (dot_shift x 2)

theorem dot_weight (x : Vec n) (p : ℚ) : dot x (weight p x) = p^2*energy x := by
  have hm : dot x (weight p x) = p^2*energy x + p*dot x (wave x) := by
    unfold dot energy weight
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [hm,dot_wave,mul_zero,add_zero]

theorem lower_turn (x : Vec n) (s : ZMod n) : -energy x ≤ dot x (shift s x) := by
  have hh : energy (shift s x) = energy x :=
    Equiv.sum_comp (Equiv.addRight s) (fun j => (x j)^2)
  have he : 0 ≤ energy x + 2*dot x (shift s x) + energy (shift s x) := by
    unfold energy dot
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_nonneg
    intro i _
    nlinarith [sq_nonneg (x i + shift s x i)]
  rw [hh] at he
  linarith

theorem lower_lap (x : Vec n) : -4*energy x ≤ dot x (lap x) := by
  have hh : dot x (lap x) = dot x (shift 1 x)+dot x (shift (-1) x) - 2*energy x := by
    unfold dot energy lap
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hh]
  linarith [lower_turn x 1,lower_turn x (-1)]

theorem lower_pressure (x : Vec n) (p a : ℚ) :
    (a*p^2-4)*energy x ≤ dot x (pressure p a x) := by
  have h : dot x (pressure p a x) = dot x (lap x) + a*dot x (weight p x) := by
    unfold dot pressure
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h,dot_weight]
  linarith [lower_lap x]

theorem dot_cost {x : Vec n} {m : ℚ} (h : ∀ i, |x i| ≤ m) (y : Vec n) :
    dot x y ≤ m*size y := by
  unfold dot size
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (le_abs_self (x i*y i)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))

end
end ShortLevel
