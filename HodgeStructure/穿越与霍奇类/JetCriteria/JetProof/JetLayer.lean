import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.Basic

/-! Boundary elimination in a filtered row of cocycles. -/
namespace JetLayer

structure Row (c m : ℕ) (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  F : ℕ → AddSubgroup A
  boundary : B →+ A
  start : ∀ z, z ∈ F 0
  lower : ∀ k, k < m * (c-1)+1 → ∀ z ∈ F k, ∃ b, z - boundary b ∈ F (k+1)

namespace Row

variable {c m : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem raiseTo (R : Row c m A B) (z : A) (k : ℕ) (hk : k ≤ m*(c-1)+1) :
    ∃ b, z - R.boundary b ∈ R.F k := by
  induction k with
  | zero => exact ⟨0,R.start _⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨y,hy⟩ := R.lower k hk _ hb
    exact ⟨b+y,by rw [map_add, ← sub_sub]; exact hy⟩

theorem upper (R : Row c m A B) (z : A) :
    ∃ b, z - R.boundary b ∈ R.F (m*(c-1)+1) :=
  R.raiseTo z _ le_rfl

theorem reaches {t : ℕ} (hc : 2 ≤ c) (ht : 2*t ≤ m) :
    t*c ≤ m*(c-1)+1 := by
  have h₁ : c ≤ 2*(c-1) := by omega
  have h₂ : t*c ≤ (2*t)*(c-1) := by
    rw [Nat.mul_comm 2 t,Nat.mul_assoc]
    exact Nat.mul_le_mul_left t h₁
  exact h₂.trans ((Nat.mul_le_mul_right _ ht).trans (Nat.le_succ _))

theorem transfer (R : Row c m A B) {K : Type} [AddCommGroup K] (read : A →+ K)
    {t : ℕ} (hc : 2 ≤ c) (ht : 2*t ≤ m)
    (hb : ∀ b, read (R.boundary b) = 0)
    (hf : ∀ k, t*c ≤ k → ∀ v ∈ R.F k, read v = 0)
    (z : A) : read z = 0 := by
  obtain ⟨b,h⟩ := R.upper z
  have h' := hf _ (reaches hc ht) _ h
  rwa [map_sub,hb, sub_zero] at h'

end Row
end JetLayer
