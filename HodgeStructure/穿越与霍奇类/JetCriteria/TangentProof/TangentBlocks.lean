namespace TangentBlocks

/-- Actual degree is d+1, excess multiplicities are a,b. -/
inductive Orbit where
  | alt (d a : Nat)
  | sym (d a : Nat)
  | pair (d a b : Nat)
  deriving DecidableEq

namespace Orbit

def twice : Orbit → Nat
  | alt d a => (d+a+1)*(d+a)
  | sym d a => (d+a+1)*(d+a+2)
  | pair d a b => 2*((d+a+1)*(d+b+1))

def linear (o : Orbit) :=
  o = alt 0 0 ∨ o = alt 0 1 ∨ o = sym 0 0 ∨ o = pair 0 0 0

def saturated (o : Orbit) :=
  o = alt 0 0 ∨ o = alt 1 0 ∨ o = sym 0 0 ∨ o = pair 0 0 0

theorem tiny (r s : Nat) (h : (r+1)*(s+1) ≤ 1) : r=0 ∧ s=0 := by
  rw [Nat.succ_mul,Nat.mul_succ] at h
  omega

theorem small (o : Orbit) (h : o.twice≤2) :
    o = alt 0 0 ∨ o = alt 1 0 ∨ o = alt 0 1 ∨ o = sym 0 0 ∨ o = pair 0 0 0 := by
  cases o with
  | alt d a =>
    change (d+a+1)*(d+a) ≤ 2 at h
    have cap : d+a ≤ 1 := by
      apply Nat.le_of_not_gt
      intro bad
      have h' := Nat.mul_le_mul (show 3≤d+a+1 by omega) (show 2≤d+a by omega)
      omega
    cases d <;> cases a <;> simp_all <;> omega
  | sym d a =>
    change (d+a+1)*(d+a+2) ≤ 2 at h
    have : d+a=0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.le_of_not_gt
      intro bad
      have h' := Nat.mul_le_mul (show 2≤d+a+1 by omega) (show 3≤d+a+2 by omega)
      omega
    simp_all
  | pair d a b =>
    change 2*((d+a+1)*(d+b+1)) ≤ 2 at h
    have := tiny (d+a) (d+b) (by omega)
    simp_all

theorem zero (o : Orbit) (h : o.twice=0) : o = alt 0 0 := by
  rcases small o (by omega) with rfl|rfl|rfl|rfl|rfl <;> simp [twice] at *

end Orbit
end TangentBlocks