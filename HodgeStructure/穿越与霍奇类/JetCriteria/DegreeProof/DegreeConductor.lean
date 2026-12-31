import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Codimension-one calculation. The normal ring and conductor criterion
are explicit hypotheses throughout. -/
namespace DegreeConductor

variable {K ι : Type*} [Field K]

structure NormalChart (K ι : Type*) [Field K] where
  base : Subring K
  normal : Subring K
  ord : ι → K → ℤ
  vmul : ∀ i a b, a ≠ 0 → b ≠ 0 → ord i (a*b) = ord i a + ord i b
  vdiv : ∀ i a b, a ≠ 0 → b ≠ 0 → ord i (a/b) = ord i a - ord i b
  regular : ∀ x, x ≠ 0 → (x ∈ normal ↔ ∀ i, 0 ≤ ord i x)
  inside : base ≤ normal

namespace NormalChart

variable (C : NormalChart K ι)

theorem vpow (i : ι) (a : K) (ha : a ≠ 0) (m : ℕ) :
    C.ord i (a^m) = (m:ℤ)*C.ord i a := by
  induction m with
  | zero =>
    have h := C.vmul i 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, C.vmul i _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]
    ring

theorem ratio {G f w : K} {m : ℕ}
    (hg : G ≠ 0) (hf : f ≠ 0) (hw : w ≠ 0)
    (hG : G ∈ C.base) (hW : w ∈ C.base)
    (support : ∀ i, C.ord i f ≤ C.ord i G ∨ (m:ℤ)*C.ord i f ≤ C.ord i w) :
    G^m*w/f^m ∈ C.normal := by
  have hg' := pow_ne_zero m hg
  have hf' := pow_ne_zero m hf
  have hh := mul_ne_zero hg' hw
  apply (C.regular _ (div_ne_zero hh hf')).mpr
  intro i
  rw [C.vdiv i _ _ hh hf', C.vmul i _ _ hg' hw, C.vpow i G hg, C.vpow i f hf]
  rcases support i with h₁ | h₂
  · have h := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)
    have h' := (C.regular w hw).mp (C.inside hW) i
    omega
  · have h := mul_nonneg (Int.natCast_nonneg m) ((C.regular G hg).mp (C.inside hG) i)
    omega

theorem kill {G f w : K} {m : ℕ}
    (hg : G ≠ 0) (hf : f ≠ 0)
    (hG : G ∈ C.base) (hW : w ∈ C.base)
    (conductor : ∀ x ∈ C.normal, G*x ∈ C.base)
    (support : ∀ i, C.ord i f ≤ C.ord i G ∨ (m:ℤ)*C.ord i f ≤ C.ord i w) :
    ∃ y ∈ C.base, G^(m+1)*w = f^m*y := by
  by_cases hw : w = 0
  · exact ⟨0,C.base.zero_mem,by simp [hw]⟩
  refine ⟨_, conductor _ (C.ratio hg hf hw hG hW support), ?_⟩
  rw [mul_left_comm (f^m) G, mul_div_cancel₀ _ (pow_ne_zero m hf), pow_succ]
  ring

theorem cube {G f w : K}
    (hg : G ≠ 0) (hf : f ≠ 0)
    (hG : G ∈ C.base) (hW : w ∈ C.base)
    (conductor : ∀ x ∈ C.normal, G*x ∈ C.base)
    (support : ∀ i, C.ord i f ≤ C.ord i G ∨ 2*C.ord i f ≤ C.ord i w) :
    ∃ y ∈ C.base, G^3*w = f^2*y := by
  exact C.kill (m := 2) hg hf hG hW conductor (by simpa using support)

end NormalChart
end DegreeConductor
