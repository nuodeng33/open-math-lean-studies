module

public import ReverseBounds.Pair
public import ReverseBounds.Charge
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

def level (n : ℕ) := Real.logb 2 (n:ℝ)
def width (a z : ℕ) := level z - level a
def piece (a z : ℕ) := strip (level z) (width a z)

variable {d j a z : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ}

lemma level_le (h : 0 < a) (le : a ≤ z) : level a ≤ level z :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast le)

lemma level_lt (h : 0 < a) (lt : a < z) : level a < level z :=
  Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast lt)

lemma level_mul (ha : 0 < a) (hd : 0 < d) : level (a*d) = level a + level d := by
  unfold level
  rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]

lemma level_two : level 2 = 1 := by
  unfold level
  push_cast
  exact Real.logb_self_eq_one (by norm_num)

lemma width_range (ha : a < z) (hz : z ≤ 2*a) : width a z ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < a := by omega
  have h := level_le (show 0 < z by omega) hz
  rw [level_mul (by decide) hp,level_two] at h
  exact ⟨sub_nonneg.mpr (level_le hp ha.le),by unfold width; linarith⟩

lemma start_bound (hd : 0 < d) (hp : 0 < a) (hz : a+d ≤ z) :
    level d ≤ level z + width a z - 2 := by
  have bound : 2*2*(a*d) ≤ z*z := by
    have sq : 4*(a*d) ≤ (a+d)^2 := by
      have he : 4*((a:ℤ)*d) ≤ ((a:ℤ)+d)^2 := by nlinarith [sq_nonneg ((a:ℤ)-d)]
      exact_mod_cast he
    nlinarith only [Nat.pow_le_pow_left hz 2, sq]
  have h := level_le (show 0 < 2*2*(a*d) by positivity) bound
  rw [level_mul (by decide) (by positivity),level_mul (by decide) (by decide),
    level_two,level_mul hp hd,level_mul (by omega) (by omega)] at h
  unfold width
  linarith

lemma step_density (ha : a < z) (hz : z ≤ 2*a) :
    Density (level z) (piece a z) := strip_density _ (width_range ha hz)

theorem affordable_overlap (ha : a < z) (hz : z ≤ 2*a)
    (zero : f 0 = 0) (ok : ∀ v ∈ D, Density (level v) (f v)) :
    Affordable D a z (fun v => overlap (piece a z) (f v)) := by
  have hx := width_range ha hz
  have zero' : overlap (piece a z) (f 0) = 0 := by simp [zero,overlap]
  have hp : 0 < a := by omega
  constructor
  · exact zero'.le
  · exact fun j hj => (step_density ha hz).overlap_le (ok j hj)
  · intro j hj le
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · linarith
    apply (ok _ hj).earlier hx
    rw [width,sub_sub_cancel]
    exact level_le pos le
  · intro j hj le
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · exact zero'.le
    exact ((ok _ hj).disjoint hx.2 (start_bound pos hp le)).le
  intro j hj pos le lt hm
  refine paired hx (ok _ hj) (ok _ hm) ?_ (level_lt (by omega) lt) ?_
  · rw [width,sub_sub_cancel]
    exact level_le pos le
  have he := level_le (show 0 < 2*j by positivity) (show 2*j ≤ a+j by omega)
  rw [level_mul (by decide) pos,level_two,add_comm] at he
  exact he

end
end MultiplicationBudget.ReverseBounds
