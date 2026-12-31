import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Filtered products and the one-step loss under every derivation. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

theorem generated (A : Set S) (r : ℕ) :
    Ideal.span A ^ r = Ideal.span (A ^ r) := Submodule.span_pow (R := S) A r

theorem member {A : Set S} {r : ℕ} {x : S} (h : x ∈ A ^ r) :
    x ∈ (Ideal.span A) ^ r := by
  rw [generated]
  exact Ideal.subset_span h

theorem tailPower (I : Ideal S) {a b : ℕ} (h : a ≤ b) : I ^ b ≤ I ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact Ideal.mul_le_left

theorem loss (A : Set S) (D : S → S)
    (prod : ∀ x y, D (x*y) = D x * y + x * D y)
    (r : ℕ) (z : S) (hz : z ∈ A ^ (r+1)) : D z ∈ Ideal.span A ^ r := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    rw [prod, pow_succ]
    exact Submodule.add_mem _ (Ideal.mul_mem_mul (ih x hx) (Ideal.subset_span hy))
      (Ideal.mul_mem_right _ _ (by rw [← pow_succ]; exact member hx))

theorem weighted (A : Set S) (w : S → ℕ) (L : ℕ) (one : w 1 = 0)
    (prod : ∀ x y, w (x*y) ≤ w x + w y)
    (low : ∀ a ∈ A, w a ≤ L) (r : ℕ) (z : S) (hz : z ∈ A ^ r) : w z ≤ r*L := by
  induction r generalizing z with
  | zero => rw [pow_zero, Set.mem_one] at hz; simp [hz, one]
  | succ r ih =>
    rw [pow_succ] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    rw [Nat.succ_mul]
    exact (prod x y).trans (Nat.add_le_add (ih x hx) (low y hy))

/-- An ideal-theoretic formulation of testing the colon by further factors. -/
def colonBy (I : Ideal S) (P : S) : Ideal S where
  carrier := {a | a * P ∈ I}
  add_mem' := by
    intro a b ha hb
    change (a+b)*P ∈ I
    rw [add_mul]; exact I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    change (a*b)*P ∈ I
    rw [mul_assoc]; exact I.mul_mem_left _ hb

theorem test {I : Ideal S} {P a : S} : a ∈ colonBy I P ↔ a * P ∈ I := Iff.rfl

theorem powersInColon {A : Set S} {I : Ideal S} {p : S} {r : ℕ}
    (pos : 1 ≤ r) (large : Ideal.span A ^ (2*r) ≤ I) (hp : p ∈ A ^ (r+1)) :
    Ideal.span A ^ (r-1) ≤ colonBy I p := by
  intro a ha
  apply test.mpr
  apply large
  rw [show 2*r = (r-1)+(r+1) by omega, pow_add]
  exact Ideal.mul_mem_mul ha (member hp)

end PolePowers
