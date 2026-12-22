module

public import StructureCompetition.CubicArithmetic.GridBounds

/-! Double the number of bits until the integer interval excludes zero. The proof of termination is erased. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

namespace DyadicTest

def bits (n : ℕ) := 16 * 2^n
def scale (n : ℕ) : ℕ := 2 ^ bits n

lemma initial : bits 0 = 16 := rfl

lemma doubled (n : ℕ) : bits (n+1) = 2 * bits n := by
  rw [bits,bits,pow_succ]
  ring

lemma shift (r n : ℕ) : numer (scale n) r = r <<< (2 * bits n) := by
  rw [Nat.shiftLeft_eq,two_mul,pow_add,scale,numer]
  ring

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (by decide) _

theorem precision (l : List IntegralTerm) (h : readZ l ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, (weight l:ℝ) < (scale n:ℝ)*|readZ l| := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((weight l:ℝ)/|readZ l|)
  refine ⟨N,fun n hn => (div_lt_iff₀ (abs_pos.mpr h)).mp (lt_of_lt_of_le hN ?_)⟩
  have hn' : n < 2 ^ n := Nat.lt_two_pow_self
  have hn'' : bits n < scale n := Nat.lt_two_pow_self
  unfold bits at hn''
  exact_mod_cast (show N ≤ scale n by omega)

theorem eventually_separated (l : List IntegralTerm) (h : readZ l ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < lo (scale n) l ∨ hi (scale n) l < 0 := by
  obtain ⟨N,hN⟩ := precision l h
  refine ⟨N,fun n hn => ?_⟩
  have hk := hN n hn
  obtain ⟨hl,hu,hw⟩ := grid_bounds (scale n) l
  have hw' : (hi (scale n) l:ℝ) - (lo (scale n) l:ℝ) ≤ (weight l:ℝ) := by
    exact_mod_cast hw
  rcases lt_or_gt_of_ne h with hneg|hpos
  · right
    rw [abs_of_neg hneg,mul_neg] at hk
    exact_mod_cast (show (hi (scale n) l:ℝ) < 0 by linarith)
  · left
    rw [abs_of_pos hpos] at hk
    exact_mod_cast (show (0:ℝ) < (lo (scale n) l:ℝ) by linarith)

noncomputable def bound (l : List IntegralTerm) (h : readZ l ≠ 0) :=
  (eventually_separated l h).choose

lemma advance {l : List IntegralTerm} {h : readZ l ≠ 0} {n : ℕ}
    (hl : ¬0 < lo (scale n) l) (hu : ¬hi (scale n) l < 0) :
    bound l h - (n+1) < bound l h - n := by
  have : n < bound l h := by
    by_contra! hn
    exact ((eventually_separated l h).choose_spec n hn).elim hl hu
  omega

def loop (l : List IntegralTerm) (h : readZ l ≠ 0) (n : ℕ) : Ordering :=
  if hl : 0 < lo (scale n) l then .gt
  else if hu : hi (scale n) l < 0 then .lt
  else loop l h (n+1)
termination_by bound l h - n
decreasing_by exact advance hl hu

theorem loop_correct (l : List IntegralTerm) (h : readZ l ≠ 0) (n : ℕ) :
    loop l h n = if 0 < readZ l then .gt else .lt := by
  rw [loop]
  obtain ⟨hl',hu',_⟩ := grid_bounds (scale n) l
  have hs : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  split
  · rename_i hl
    have hh := lt_of_lt_of_le (show (0:ℝ) < lo (scale n) l by exact_mod_cast hl) hl'
    rw [ite_eq_left (pos_of_mul_pos_right hh hs.le)]
  · rename_i hl
    split
    · rename_i hu
      have hh := lt_of_le_of_lt hu' (show (hi (scale n) l:ℝ) < 0 by exact_mod_cast hu)
      rw [ite_eq_right (not_lt.mpr (neg_of_mul_neg_right hh hs.le).le)]
    · exact loop_correct l h (n+1)
termination_by bound l h - n
decreasing_by exact advance ‹_› ‹_›

end DyadicTest

end StructureCompetition.CubicArithmetic
