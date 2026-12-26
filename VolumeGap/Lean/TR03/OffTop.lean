module

public import TR03.Direction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Adjacent minor layers at arbitrary distance from the rank.
A fourth-moment identity advances the excess rank by one at each step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

theorem carry_direction {a b : ℝ}
    (ih : ∀ Q : Sq ι, Projection Q → Q.trace = P.trace-1 →
      a * layer (j-1) Q ≤ b * layer j Q) (hp : Projection P) :
    a * (layer (j-1) P * ((P.trace-((j-1:ℕ):ℝ)) * (P.trace-((j-1:ℕ):ℝ)+2))) ≤
      b * (layer j P * ((P.trace-j) * (P.trace-j+2))) := by
  have h (z : ι → ℝ) :
      a * (quad P z ^ 2 * layer (j-1) (drop P z)) ≤
        b * (quad P z ^ 2 * layer j (drop P z)) := by
    by_cases hz : quad P z = 0
    · simp [hz]
    obtain ⟨hq,ht⟩ := project_drop hp z hz
    rw [mul_left_comm a,mul_left_comm b]
    exact mul_le_mul_of_nonneg_left (ih _ hq ht) (sq_nonneg _)
  have hh := rule_mono h
  rw [rule_mul,rule_mul b,drop_rule_layer hp,drop_rule_layer hp] at hh
  apply le_of_mul_le_mul_left _ (count_pos ι)
  linarith only [hh]

theorem off_top (e : ℕ) (hj : 1 ≤ j) (hp : Projection P) (ht : P.trace = (j:ℝ)+e) :
    ((e:ℝ)+1)*((e:ℝ)+3)*layer (j-1) P ≤
    (Fintype.card ι : ℝ)*((j:ℝ)+2)*layer j P := by
  induction e generalizing P with
  | zero =>
    rw [Nat.cast_zero,add_zero] at ht
    simpa using Cof.layer_bound hj hp ht
  | succ e ih =>
    have hc : P.trace - 1 = (j:ℝ)+e := by rw [ht,Nat.cast_succ]; ring
    have hh := carry_direction (a:=((e:ℝ)+1)*((e:ℝ)+3))
      (b:=(Fintype.card ι : ℝ)*((j:ℝ)+2)) (j:=j)
      (fun Q hq he => ih hq (he.trans hc)) hp
    have h₁ : P.trace - ((j-1:ℕ):ℝ) = (e:ℝ)+2 := by
      rw [ht,Nat.cast_sub hj,Nat.cast_one,Nat.cast_succ]
      ring
    have h₂ : P.trace - j = (e:ℝ)+1 := by rw [ht,Nat.cast_succ];ring
    rw [h₁,h₂] at hh
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((e:ℝ)+1)*((e:ℝ)+3))
    rw [Nat.cast_succ]
    linarith only [hh]

end TR03.Angle
