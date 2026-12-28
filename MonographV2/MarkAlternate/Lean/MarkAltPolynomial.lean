import MarkAltData
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the split-arm differential as ordinary univariate polynomials. -/
namespace MF25.MarkAlt
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

def expand : Row → K[X]
  | [] => 0
  | y :: ys => C y + X * expand ys

theorem expand_coeff (p : Row) (j : ℕ) :
    (expand p).coeff j = p.getD j 0 := by
  induction p generalizing j with
  | nil => simp [expand]
  | cons a p ih =>
    cases j with
    | zero => simp [expand]
    | succ j =>
      rw [expand,coeff_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_X_mul,ih]
      rfl

theorem expand_plus (p q : Row) : expand (plus p q) = expand p + expand q := by
  induction p generalizing q with
  | nil => simp [expand,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [expand,plus]
    | cons b q =>
      rw [plus,expand,expand,expand,ih,map_add]
      ring

theorem expand_times (b : K) (p : Row) : expand (times b p) = C b * expand p := by
  by_cases hb : b = 0
  · simp [hb,times,expand]
  simp only [times,ite_eq_right hb]
  induction p with
  | nil => simp [expand]
  | cons a p ih =>
    rw [List.map_cons,expand,expand,ih,map_mul]
    ring

theorem expand_minus (p q : Row) : expand (minus p q) = expand p - expand q := by
  simp [minus,expand_plus,expand_times,sub_eq_add_neg]

theorem expand_prod (p q : Row) : expand (prod p q) = expand p * expand q := by
  induction p with
  | nil => simp [expand,prod]
  | cons a p ih =>
    cases q with
    | nil => simp [expand,prod]
    | cons b q =>
      rw [prod,expand_plus,expand_times]
      change C a * expand (b::q) + (C 0 + X * expand (prod p (b::q))) =
        (C a + X * expand p) * expand (b::q)
      rw [ih,map_zero]
      ring
      simp

theorem squared_arms (k : Arm) :
    expand (value k) =
      expand (J k)^2 - C (k 4*quart) * expand (Q k)^2 +
      expand (readout (k 8) (k 9) (k 10) (k 11) (k 12) (k 13)) := by
  unfold value
  rw [expand_plus,expand_minus,expand_times,expand_prod,expand_prod,sq,sq]

theorem pair_recovery (alt : Bool) (s : Fin 21) :
    let i := fst s
    let j := snd s
    let vi := expand (value (atMark alt i))
    let vj := expand (value (atMark alt j))
    let beta := root alt i
    let D := atMark alt j 0 - atMark alt i 0
    D ≠ 0 ∧ D * reciprocal alt s = 1 ∧
    expand (G alt) = C (reciprocal alt s) * (vj - vi) ∧
    expand (F alt) = vi - C beta * expand (G alt) := by
  intro i j vi vj beta D
  obtain ⟨hn,he,hi⟩ := denominators alt s
  have r (a : Fin 7) : expand (value (atMark alt a)) =
      expand (F alt) + C (root alt a) * expand (G alt) := by
    rw [(reconstructed alt a).2.2.2.2.2.2.2.2.2.2.2,expand_plus,expand_times]
  refine ⟨hn,hi,?_,?_⟩
  · rw [he] at hi
    have hi' := congrArg (C (R:=K)) hi
    rw [map_mul,map_sub,map_one] at hi'
    dsimp only [vi,vj,i,j]
    rw [r,r]
    linear_combination -(expand (G alt))*hi'
  · unfold vi beta
    rw [r]
    ring

/-- These are coefficients in positions 0 through 42, without evaluating at sample nodes. -/
theorem ordinary_jacobian (alt : Bool) (col i : Fin 43) (r : Fin 21) :
    let vi := expand (differential (atMark alt (fst r)) 8 col)
    let vj := expand (differential (atMark alt (snd r)) 22 col)
    let D' := flag col 22 - flag col 8
    let G' := C (reciprocal alt r) * (vj - vi - C D' * expand (G alt))
    let F' := vi - C (flag col 36) * expand (G alt) - C (root alt (fst r)) * G'
    physical alt r i col =
      (F' * expand (G alt) + expand (F alt) * G' +
        expand (change col (-3) 1 3) + expand (readColumn col 37)).coeff i.val := by
  intro vi vj D' G' F'
  unfold physical jacobian
  rw [← expand_coeff]
  dsimp only [column]
  simp only [expand_plus,expand_prod,expand_minus,expand_times]
  rfl

#print axioms squared_arms
#print axioms pair_recovery
#print axioms ordinary_jacobian
end
end MF25.MarkAlt
