import CubicBits.Optimal

namespace CubicBits

def bits (m : Nat) : Nat := test 10725 m + 2*test 5590 m + 4*test 13932 m

def read_check (x : Row) : Bool :=
    bits (plus x)==extra x && bits (minus x)==extra x &&
    test 10725 (plus x)==test 10725 (minus x) &&
    test 5590 (plus x)==test 5590 (minus x) &&
    test 13932 (plus x)==test 13932 (minus x)

def walk (a : Nat) : Bool :=
  (List.range 29).all fun b => (List.range 29).all fun c =>
    let d := last a b c
    if 0 < a && a ≤ b && b ≤ c && c ≤ d then read_check (a,b,c,d) else true

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
theorem bits_checked : (List.range 29).all walk = true := by decide +kernel

theorem approved_bits {x : Row} (hx : admissible x) : read_check x := by
  rcases x with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd,hq,hs⟩ := hx
  have allb := List.all_eq_true.mp bits_checked a (List.mem_range.mpr (by omega))
  have allc := List.all_eq_true.mp allb b (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp allc c (List.mem_range.mpr (by omega))
  simpa only [last_of_sum hs hq,ha,hb,hc,hd,decide_true,Bool.true_and,ite_true] using h

theorem three_invariant : invariant 10725 ∧ invariant 5590 ∧ invariant 13932 := by
  refine ⟨⟨by decide,?_⟩, ⟨by decide,?_⟩,⟨by decide,?_⟩⟩
  all_goals
    intro x hx
    have h := approved_bits hx
    simp only [read_check,Bool.and_eq_true,beq_iff_eq] at h
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem three_suffice {x y : Row} (hx : admissible x) (hy : admissible y)
    (hs : support x=support y) (h1 : test 10725 (plus x)=test 10725 (plus y))
    (h2 : test 5590 (plus x)=test 5590 (plus y))
    (h3 : test 13932 (plus x)=test 13932 (plus y)) : oriented x y := by
  have h := approved_bits hx
  have k := approved_bits hy
  simp only [read_check,Bool.and_eq_true,beq_iff_eq] at h k
  apply restore hx hy hs
  rw [← h.1.1.1.1, ← k.1.1.1.1]
  unfold bits
  rw [h1,h2,h3]

end CubicBits
