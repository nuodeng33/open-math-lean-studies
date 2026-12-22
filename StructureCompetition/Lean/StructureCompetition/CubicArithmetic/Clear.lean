module

public import StructureCompetition.CubicArithmetic.Grouping

/-! Clear denominators by their least common multiple, without assuming the input sum is nonzero. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

namespace DyadicTest

abbrev IntegralTerm := ℤ × ℕ

def denominator : List Term → ℕ
  | [] => 1
  | a :: l => Nat.lcm a.1.den (denominator l)

def whole (d : ℕ) (q : ℚ) : ℤ := q.num * ↑(d/q.den)

def cleared (d : ℕ) (l : List Term) : List IntegralTerm :=
  l.filterMap fun a => if a.1 = 0 then none else some (whole d a.1,a.2)

noncomputable def readZ (u : List IntegralTerm) :=
  (u.map fun a => (a.1:ℝ) * Real.sqrt (a.2:ℝ)).sum

lemma denominator_pos (l : List Term) : 0 < denominator l := by
  induction l with
  | nil => exact zero_lt_one
  | cons a l ih => exact Nat.lcm_pos a.1.den_pos ih

lemma divides {l : List Term} {a : Term} (ha : a ∈ l) : a.1.den ∣ denominator l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

lemma whole_correct {d : ℕ} {q : ℚ} (h : q.den ∣ d) :
    (whole d q : ℚ) = q*d := by
  rw [whole,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_assoc,
    ← Nat.cast_mul,Nat.mul_div_cancel' h]

lemma cleared_correct {d : ℕ} {l : List Term} (h : ∀ a ∈ l, a.1.den ∣ d) :
    readZ (cleared d l) = (d:ℝ) * readQ l := by
  induction l with
  | nil => simp [readZ,readQ,cleared]
  | cons a l ih =>
    have he := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hw := congrArg ((↑) : ℚ → ℝ) (whole_correct (h a List.mem_cons_self))
    push_cast at hw
    by_cases ha : a.1 = 0
    · simpa [readZ,readQ,cleared,ha] using he
    · simp only [readZ,readQ,cleared,List.filterMap_cons,ha,↓reduceIte,
        List.map_cons,List.sum_cons,hw] at he ⊢
      rw [he]
      ring

def prepare (l : List Term) := cleared (denominator (group l)) (group l)

theorem prepare_value (l : List Term) :
    readZ (prepare l) = (denominator (group l):ℝ) * readQ l := by
  rw [prepare,cleared_correct (fun _ h => divides h),(group_correct l).2]

theorem group_zero (l : List Term) : (∀ a ∈ group l, a.1 = 0) ↔ readQ l = 0 := by
  rw [← zero_iff (group_correct l).1,(group_correct l).2]

theorem prepare_nonzero (l : List Term) (h : ¬∀ a ∈ group l, a.1 = 0) :
    readZ (prepare l) ≠ 0 := by
  rw [prepare_value]
  have hd := denominator_pos (group l)
  exact mul_ne_zero (by positivity) (mt (group_zero l).mpr h)

end DyadicTest

end StructureCompetition.CubicArithmetic
