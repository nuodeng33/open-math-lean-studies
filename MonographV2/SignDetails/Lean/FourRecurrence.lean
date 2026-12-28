module
public import SignBudget.JetSeven

/-! The rescaled square-root recurrence in §10.4.1.
There is no division by the leading coefficient, even at a = 0. -/
@[expose] public section
namespace SignBudget.Four.Book
open Polynomial
open scoped Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def Recurrence (p : Poly) (d : ℕ → ℝ) : Prop :=
  d 0 = 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 9 →
    d j = ((p.coeff 16)^(j-1) * p.coeff (16-j) -
      ∑ i ∈ Finset.range (j-1), d (i+1) * d (j-(i+1)))/2

def coefficients (p : Poly) : ℕ → ℝ :=
  let d1 := ((p.coeff 16)^0 * p.coeff 15 - (0))/2
  let d2 := ((p.coeff 16)^1 * p.coeff 14 - (d1*d1))/2
  let d3 := ((p.coeff 16)^2 * p.coeff 13 - (d1*d2 + d2*d1))/2
  let d4 := ((p.coeff 16)^3 * p.coeff 12 - (d1*d3 + d2*d2 + d3*d1))/2
  let d5 := ((p.coeff 16)^4 * p.coeff 11 - (d1*d4 + d2*d3 + d3*d2 + d4*d1))/2
  let d6 := ((p.coeff 16)^5 * p.coeff 10 - (d1*d5 + d2*d4 + d3*d3 + d4*d2 + d5*d1))/2
  let d7 := ((p.coeff 16)^6 * p.coeff 9 - (d1*d6 + d2*d5 + d3*d4 + d4*d3 + d5*d2 + d6*d1))/2
  let d8 := ((p.coeff 16)^7 * p.coeff 8 - (d1*d7 + d2*d6 + d3*d5 + d4*d4 + d5*d3 + d6*d2 + d7*d1))/2
  let d9 := ((p.coeff 16)^8 * p.coeff 7 - (d1*d8 + d2*d7 + d3*d6 + d4*d5 + d5*d4 + d6*d3 + d7*d2 + d8*d1))/2
  fun j => if h : j < 10 then (![1,d1,d2,d3,d4,d5,d6,d7,d8,d9] : Fin 10 → ℝ) ⟨j,h⟩ else 0

theorem coefficients_spec (p : Poly) : Recurrence p (coefficients p) := by
  refine ⟨rfl,?_⟩
  intro j hj h9
  interval_cases j <;> simp only [Nat.reduceSub,Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;> rfl

theorem unique_to_nine {p : Poly} {d : ℕ → ℝ} (h : Recurrence p d)
    {n : ℕ} (hn : n ≤ 9) : d n = coefficients p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · rw [hn0,h.1,(coefficients_spec p).1]
    rw [h.2 n (by omega) hn,(coefficients_spec p).2 n (by omega) hn]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ih (i+1) (by omega) (by omega),ih (n-(i+1)) (by omega) (by omega)]

theorem ninth (p : Poly) : 65536 * coefficients p 9 = obstructionAt p := by
  simp only [coefficients, show (9:ℕ) < 10 by decide, dite_true,
    obstructionAt, obstruction]
  norm_num [Matrix.cons_val]
  ring

theorem ninth_of_recurrence {p : Poly} {d : ℕ → ℝ} (h : Recurrence p d) :
    65536 * d 9 = obstructionAt p := by
  rw [unique_to_nine h (by decide : 9 ≤ 9),ninth]

def surface (a b c : ℝ) : Poly := C a * Z + remainder7 b c

theorem surface_top (a b c : ℝ) : (surface a b c).coeff 16 = a := by
  rw [surface,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    ((remainder7_deg b c).trans_lt (by decide : 15 < 16))]
  norm_num [Z,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_one]

theorem surface_eq (a b c : ℝ) :
    surface a b c = C a * (X^2-1)^8 - C (1/429) * hermite + (X^2-1)^7 * (C b*X+C c) := by
  rw [surface,Z_eq,remainder7,map_neg]
  ring

theorem surface_iff (a b c : ℝ) :
    (∃ d, Recurrence (surface a b c) d ∧ d 9 = 0) ↔
      obstructionAt (C a * Z + remainder7 b c) = 0 := by
  change _ ↔ obstructionAt (surface a b c) = 0
  rw [← ninth]
  constructor
  · rintro ⟨d,hd,h9⟩
    rw [← unique_to_nine hd (by decide : 9 ≤ 9),h9,mul_zero]
  intro h
  exact ⟨_,coefficients_spec _,(mul_eq_zero.mp h).resolve_left (by norm_num)⟩

#print axioms coefficients_spec
#print axioms unique_to_nine
#print axioms ninth
#print axioms ninth_of_recurrence
#print axioms surface_top
#print axioms surface_eq
#print axioms surface_iff

end
end SignBudget.Four.Book
