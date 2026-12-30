import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

def sandwich (J : Submodule K (Matrix I I K)) (Z : Matrix I I K) :=
  ∀ X ∈ J, ∀ Y ∈ J, X * Z * Y + Y * Z * X ∈ J

def jordan (J : Submodule K (Matrix I I K)) :=
  ∀ X ∈ J, ∀ Y ∈ J, X * Y + Y * X ∈ J

theorem linearity {S : Set (Matrix I I K)} (hs : ∀ A ∈ S, sandwich J A)
    (hz : Z ∈ Submodule.span K S) : sandwich J Z := by
  induction hz using Submodule.span_induction with
  | mem u hu => exact hs _ hu
  | zero =>
    intro X _ Y _
    simp
  | add x y _ _ h g =>
    intro X hx Y hy
    simp only [Matrix.mul_add,Matrix.add_mul]
    rw [add_add_add_comm]
    exact J.add_mem (h _ hx _ hy) (g _ hx _ hy)
  | smul a x _ h =>
    intro X hx Y hy
    simp only [Matrix.mul_smul,Matrix.smul_mul,←smul_add]
    exact J.smul_mem a (h _ hx _ hy)

variable [CharZero K]

omit [Fintype I] [DecidableEq I] in
theorem halve (hx : X + X ∈ J) : X ∈ J := by
  apply (J.smul_mem_iff (show (2:K) ≠ 0 from two_ne_zero)).mp
  rwa [two_smul]

theorem centralMul (hu : 1 ∈ J) (hs : sandwich J Z)
    (hc : ∀ X ∈ J, Z * X = X * Z) (hx : X ∈ J) : X*Z ∈ J := by
  have h := hs X hx 1 hu
  rw [Matrix.mul_one,Matrix.one_mul,hc _ hx] at h
  exact halve h

theorem restore (hu : 1 ∈ J) (hs : sandwich J Z)
    (hc : ∀ X ∈ J, Z * X = X * Z)
    (hi : Function.Injective (fun X : Matrix I I K => X*Z)) :
    jordan J := by
  let f : J →ₗ[K] J :=
    ((LinearMap.mulRight K Z).comp J.subtype).codRestrict J
      (fun A => centralMul hu hs hc A.property)
  have hin : Function.Injective f := by
    intro X Y h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  intro X hx Y hy
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hin ⟨X,hx⟩
  have hax : a.val * Z = X := congrArg Subtype.val ha
  have h := hs a.val a.property Y hy
  rw [Matrix.mul_assoc Y Z, hc _ a.property, hax] at h
  exact h

end
end SignedBlocks
