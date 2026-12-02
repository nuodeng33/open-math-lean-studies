import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Mixed Taylor identities in the quartic-leading B chart. -/
namespace MF25.QuarticScale
variable {K : Type*} [Field K] [CharZero K]

/-- A pure translation in the first odd perturbation forces the T5
residue to vanish, by comparing the two coefficients of the octic. -/
theorem translation_forces_zero (B ell v y : K)
    (hb : B=2*y) (hl : ell=(8*y-3*B)/2)
    (hc : B-ell-2*v/3=y) : v=0 := by
  linear_combination (-3/2:K)*hc+(-3/2:K)*hl+(15/4:K)*hb

/-- Odd-degree residues cannot acquire the constant quadratic root. -/
theorem nonzero_middle (q h u v : K)
    (hq : q^2=3/4-2*u*v/(3*h)) (hn : ∀ z : K, z^2 ≠ 3) :
    u ≠ 0 ∧ v ≠ 0 := by
  have aux (H : u*v=0) : False := by
    rw [show 2*u*v=2*(u*v) by ring,H] at hq
    have sq : (2*q)^2=3 := by linear_combination 4*hq
    exact hn (2*q) sq
  exact ⟨fun H => aux (by rw [H]; ring), fun H => aux (by rw [H]; ring)⟩

/-- Recenter by the translations at deficits 2 and 3. Only one
independent target combination remains at the mixed deficit. -/
theorem mixed_heads (P Q a b W : K) :
    let A := 2*P+a
    let B := 2*Q+b
    let k := P-3*a/2
    let l := Q-3*b/2
    let d := A+k
    let e := B+l
    let χ := (W+56*P*Q-4*A*e-4*B*d+4*A*B-2*d*e)/3
    χ-A*l-B*k+2*k*l=W/3+10*a*b ∧
      χ-P*B-Q*A+2*P*Q=W/3+5*a*b/2 ∧
      χ+A*l+B*k-2*P*e-2*Q*d+6*P*Q=W/3-a*b/2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

#print axioms translation_forces_zero
#print axioms nonzero_middle
#print axioms mixed_heads
end MF25.QuarticScale
