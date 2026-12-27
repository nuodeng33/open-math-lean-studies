module

public import LogRank.JointRate

/-!
An upper bound on growth above the first level survives products,
even for arbitrary seeds and for different quotient spaces at the
two consecutive levels. The factors act on a common input set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

open ProductGrowth Paired
variable {X : Type} [Fintype X] {U V : Space X} {a b c d r : ℕ}

def Bound (V : Space X) (a b : ℕ) : Prop :=
  ∀ (D E : Space X), V*D ≤ E → ∀ (i : ℕ) (S : Space X),
    a*inc E (V^(i+2)*S) ≤ b*inc D (V^(i+1)*S)

omit [Fintype X] in
theorem Bound.weaken (h : Bound V a b) (hp : 0 < a) (hd : c*b ≤ d*a) :
    Bound V c d := by
  intro D E he i S
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left _ (h D E he i S)).trans
  rw [← Nat.mul_assoc,← Nat.mul_assoc a,Nat.mul_comm a d]
  exact Nat.mul_le_mul_right _ hd

theorem single (hr : 3 ≤ r) (hu : dim U ≤ r) : Bound U 3 (2*r) := by
  intro D E hd i S
  have he := rate U D E hd (i+1) S
  have hh : 3*(dim U + (i+1)) ≤ (i+1+1)*(2*r) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < i+1+1)
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left 3 he).trans
  rw [← Nat.mul_assoc,← Nat.mul_assoc (i+1+1)]
  exact Nat.mul_le_mul_right _ hh

omit [Fintype X] in
theorem Bound.product (h : Bound U a b) (g : Bound V c d) :
    Bound (U*V) (a*c) (b*d) := by
  intro D E he i S
  rw [mul_assoc] at he
  have hx := h (V*D) E he i (V^(i+2)*S)
  have hy := g D (V*D) le_rfl i (U^(i+1)*S)
  rw [mul_left_comm (V^(i+2)),mul_left_comm (V^(i+1))] at hy
  rw [mul_pow,mul_pow,mul_assoc (U^(i+2)),mul_assoc (U^(i+1)),
    Nat.mul_comm a c,Nat.mul_assoc c,Nat.mul_assoc b]
  exact (Nat.mul_le_mul_left _ hx).trans
    ((Nat.mul_left_comm _ _ _).le.trans (Nat.mul_le_mul_left _ hy))

omit [Fintype X] in
theorem Bound.raw (h : Bound U a b) (i : ℕ) (S : Space X) :
    a*dim (U^(i+2)*S) ≤ b*dim (U^(i+1)*S) := by
  have ht := h ⊥ ⊥ (by rw [Submodule.mul_bot]) i S
  simpa only [inc,bot_sup_eq,dim_bot,Nat.sub_zero] using ht

end LogRank.Dilute
