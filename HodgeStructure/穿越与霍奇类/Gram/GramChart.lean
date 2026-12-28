import TraceInput
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Basic.Real.Basic

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

variable {K : Type} [Field K] [CharZero K] {q : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local model is K[t]/(t^(q+1)), then a polynomial variable u
and the localization inverting u. -/
abbrev Fibre (K : Type) [Field K] (q : ℕ) := AdjoinRoot ((X : K[X])^(q+1))
abbrev RingAt (K : Type) [Field K] (q : ℕ) := (Fibre K q)[X]
abbrev OpenAt (K : Type) [Field K] (q : ℕ) := Localization.Away (X : RingAt K q)

def t (K : Type) [Field K] (q : ℕ) : Fibre K q := AdjoinRoot.mk (X^(q+1)) X
def base (K : Type) [Field K] (q : ℕ) : K →+* Fibre K q := AdjoinRoot.of _
def bd (K : Type) [Field K] (q : ℕ) : RingAt K q →+* Fibre K q := evalRingHom 0
def loc (K : Type) [Field K] (q : ℕ) : RingAt K q →+* OpenAt K q := algebraMap _ _
def inv (K : Type) [Field K] (q : ℕ) : OpenAt K q :=
  IsLocalization.Away.invSelf (X : RingAt K q)
def emb (K : Type) [Field K] (q : ℕ) : K →+* RingAt K q := C.comp (base K q)
def shift (K : Type) [Field K] (q : ℕ) := loc K q (C (t K q))

omit [CharZero K] in
theorem stop (K : Type) [Field K] (q : ℕ) : (t K q)^(q+1) = 0 := by
  rw [t,← map_pow,AdjoinRoot.mk_self]

theorem alive (K : Type) [Field K] (q : ℕ) : (t K q)^q ≠ 0 := by
  rw [t,← map_pow]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow _) (pow_ne_zero _ X_ne_zero)
  simp

theorem inject (K : Type) [Field K] (q : ℕ) : Function.Injective (loc K q) :=
  IsLocalization.injective (OpenAt K q) (M := Submonoid.powers (X : RingAt K q))
    (Submonoid.powers_le.mpr X_mem_nonZeroDivisors)

theorem unit (K : Type) [Field K] (q : ℕ) : loc K q X * inv K q = 1 :=
  IsLocalization.Away.mul_invSelf (X : RingAt K q)

theorem half (K : Type) [Field K] [CharZero K] (q : ℕ) : ∃ c : RingAt K q, c+c=1 := by
  have h : (2:K) ≠ 0 := two_ne_zero
  refine ⟨emb K q (2:K)⁻¹,?_⟩
  rw [← map_add,← two_mul,mul_inv_cancel₀ h,map_one]

theorem torsion (K : Type) [Field K] [CharZero K] (q : ℕ) :
    Module.IsTorsionFree ℤ (Fibre K q) := Module.IsTorsionFree.trans K

theorem shift_stop (K : Type) [Field K] (q : ℕ) : (shift K q)^(q+1) = 0 := by
  rw [shift,← map_pow,← map_pow,stop,map_zero,map_zero]

theorem specialization_nil {S : Type*} [CommRing S] {s : S} (hs : s^(q+1) = 0)
    (A : Matrix ι ι S) (ha : (Ideal.Quotient.mk (Ideal.span {s})).mapMatrix A = 0) :
    A^(q+1) = 0 := by
  have h (i j : ι) : ∃ y : S, A i j = s*y := by
    have hm := congrArg (fun M => M i j) ha
    change Ideal.Quotient.mk (Ideal.span {s}) (A i j) = 0 at hm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  choose B hb using h
  have e : A = s • Matrix.of B := by
    ext i j
    exact hb i j
  rw [e,smul_pow,hs,zero_smul]

end BoundaryGram
end
