import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Pi

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

/-- Change in the parabolic cocycle after a moving point circles puncture i.
The local coefficient of the moving point has monodromy -1. -/
def row (i : I) (h : V) (j : I) : V :=
  if i = j then -(g j h + h) else
    if i < j then -(g j h - h) else g j h - h

def hit (i : I) : (I → V) →ₗ[K] V where
  toFun v := (g i).symm (v i)
  map_add' x y := by simp
  map_smul' a x := by simp

def move (i : I) (v : I → V) := v + row g i (hit g i v)

def level (i : I) : Submodule K V := LinearMap.range ((g i).toLinearMap - LinearMap.id)

omit [LinearOrder I] in
theorem level_mem (i : I) (x : V) : g i x - x ∈ level g i :=
  LinearMap.mem_range_self ((g i).toLinearMap - LinearMap.id) x

omit [LinearOrder I] in
theorem same_level {i : I} {v : V} (h : v ∈ level g i) :
    (g i).symm v ∈ level g i := by
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp h
  change g i x - x = v at hx
  rw [← hx, map_sub, LinearEquiv.symm_apply_apply]
  simpa using level_mem g i ((g i).symm x)

theorem move_self (i : I) (v : I → V) : move g i v i = -hit g i v := by
  change v i + row g i (hit g i v) i = _
  have h : g i (hit g i v) = v i := LinearEquiv.apply_symm_apply _ _
  simp [row,h]

theorem row_mem (i : I) {x : V} (h : x ∈ level g i) (j : I) :
    row g i x j ∈ level g j := by
  unfold row
  split
  · next hi =>
      subst i
      apply Submodule.neg_mem
      have e : g j x + x = (g j x - x) + x + x := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ (level_mem g j x) h) h
  · split
    · exact Submodule.neg_mem _ (level_mem g j x)
    · exact level_mem g j x

def chord : Submodule K (I → V) :=
  Submodule.span K {z | ∃ i x, x ∈ level g i ∧ row g i x = z}

theorem in_chord (i : I) {x : V} (h : x ∈ level g i) :
    row g i x ∈ chord g := Submodule.subset_span ⟨i,x,h,rfl⟩

theorem chord_levels {v : I → V} (h : v ∈ chord g) (i : I) : v i ∈ level g i := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,x,hx,rfl⟩ := hy
    exact row_mem g j hx i
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem chord_stable (i : I) {v : I → V} (h : v ∈ chord g) :
    move g i v ∈ chord g :=
  Submodule.add_mem _ h (in_chord g i (same_level g (chord_levels g h i)))

end Prism
