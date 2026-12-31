import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Abel

noncomputable section
namespace Torelli
open LinearMap Module

variable {E H D C : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

/-- E is the relative space, D the boundary labels, H absolute classes and
C their restrictions to the section. g is one turn with labels fixed.
Only the restriction of tau to the primitive subspace has meaning. -/
structure Frame (E H D C : Type*) [AddCommGroup E] [Module ℚ E]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup D] [Module ℚ D]
    [AddCommGroup C] [Module ℚ C] where
  mark : E →ₗ[ℚ] D
  abs : E →ₗ[ℚ] H
  res : H →ₗ[ℚ] C
  j : D →ₗ[ℚ] C
  g : E →ₗ[ℚ] E
  tau : H →ₗ[ℚ] E
  sectionMap : D →ₗ[ℚ] E
  commute : ∀ x, res (abs x) = j (mark x)
  primitive : ∀ p, res p = 0 → ∃ x, mark x = 0 ∧ abs x = p
  right : ∀ z, mark (sectionMap z) = z
  fixed : ∀ z, g (sectionMap z) = sectionMap z
  old : ∀ x, mark x = 0 → g x - x = tau (abs x)
  same_mark : ∀ x, mark (g x) = mark x
  same_abs : ∀ x, abs (g x) = abs x

variable (s : Frame E H D C)

def readout : D →ₗ[ℚ] H := s.abs.comp s.sectionMap
def stepMap : E →ₗ[ℚ] E := s.g - LinearMap.id

theorem section_res (z : D) : s.res (readout s z) = s.j z := by
  simp only [readout,LinearMap.comp_apply,s.commute,s.right]

theorem erase (x : E) : s.mark (x - s.sectionMap (s.mark x)) = 0 := by
  rw [map_sub,s.right,sub_self]

theorem change (x : E) : stepMap s x = s.tau (s.abs x - readout s (s.mark x)) := by
  have h := s.old _ (erase s x)
  rw [map_sub,s.fixed,map_sub s.abs] at h
  change s.g x - x = s.tau (s.abs x - s.abs (s.sectionMap (s.mark x)))
  rw [← h]
  abel

theorem primitive_error (x : E) : s.res (s.abs x - readout s (s.mark x)) = 0 := by
  rw [map_sub,s.commute,section_res,sub_self]

theorem no_second_change (x : E) : stepMap s (stepMap s x) = 0 := by
  rw [change]
  change s.tau (s.abs (s.g x - x) - readout s (s.mark (s.g x - x))) = 0
  simp only [map_sub,s.same_abs,s.same_mark,sub_self,map_zero]

end Torelli
