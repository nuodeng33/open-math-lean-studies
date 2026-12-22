module

public import ShiftProfiles.Convex

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

namespace Slots

variable {s c : ℕ → ℕ} {a t i j y z l x k J B : ℕ} {d : ℝ}

lemma Assigned.many (h : Assigned s c a l d t) (ai : a ≤ i) (hi : i < t)
    (span : y+x ≤ s i) :
    (x:ℝ)*(2*d+c i) ≤ 2*(l:ℝ)*((count s a i y:ℝ)-count s a i (y+x)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have prev := ih (by omega)
    have next := h.earlier _ ai hi (y+x) (by omega)
    have eq : (count s a i (y+x):ℝ) = count s a i (y+x+1) + (load s a i (y+x):ℝ) := by
      exact_mod_cast (step s a i (y+x)).symm
    rw [Nat.cast_succ,←Nat.add_assoc]
    rw [eq] at prev
    linarith only [prev,next]

lemma Assigned.pressure (h : Assigned s c a l d t) (pos : 0 < l)
    (room : (2:ℝ)*B < d) (ai : a ≤ i) (hi : i < t)
    (middle : 2*l ≤ y) (chosen : y ≤ s i) :
    count s a i y + c i + 2*B < count s a i 0 ∧
    2*count s a i y + c i + 4*B < 2*count s a i (y-l) := by
  have lp : 0 < (l:ℝ) := by exact_mod_cast pos
  have first := h.many ai hi (show 0+2*l ≤ s i by omega)
  have second := h.many ai hi (show y-l+l ≤ s i by omega)
  rw [Nat.zero_add,Nat.cast_mul,Nat.cast_ofNat] at first
  rw [Nat.sub_add_cancel (by omega : l ≤ y)] at second
  have le : (count s a i y:ℝ) ≤ count s a i (2*l) := by
    exact_mod_cast anti s a i middle
  have f : 2*d+c i ≤ (count s a i 0:ℝ)-count s a i (2*l) :=
    le_of_mul_le_mul_left first (by positivity)
  have g : 2*d+c i ≤ 2*((count s a i (y-l):ℝ)-count s a i y) := by
    apply le_of_mul_le_mul_left _ lp
    linarith only [second]
  have one : (count s a i y:ℝ)+c i+2*B < count s a i 0 := by linarith
  have two : 2*(count s a i y:ℝ)+c i+4*B < 2*(count s a i (y-l):ℝ) := by linarith
  exact ⟨by exact_mod_cast one,by exact_mod_cast two⟩

theorem Assigned.predecessors (h : Assigned s c a l d t) (pos : 0 < l)
    (room : (2:ℝ)*B < d) (ai : a ≤ i) (hi : i < t) (cap : Capped s a i J)
    (middle : 2*l ≤ y) (chosen : y ≤ s i)
    (one : x ≤ count s a i y + (c i+B)) (two : z ≤ count s a i y + (c i+B))
    (sum : x+z ≤ 2*count s a i y + (c i+B)) :
    ∃ u v, u < J ∧ v < J ∧ x+B < count s a i u ∧ z+B < count s a i v ∧
      2*(y-l) ≤ u+v+2 := by
  obtain ⟨low,high⟩ := h.pressure pos room ai hi middle chosen
  exact pair cap (h.sorted hi.le) (by omega) (by omega) (by omega)

end Slots

end
end MultiplicationBudget.ShiftProfiles
