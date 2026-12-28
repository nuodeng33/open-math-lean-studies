module

public import StructureCompetition.SevenMarks.BottomTest

/-!
# Identically zero residual tests give a moving positive square

SEVEN-MARK-BOUND-CHECK.md §1. Vary B with derivative B. The
remaining two entries have derivatives uB−C and vB−D′, including
when one of the entries vanishes.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def drift (s : Axes) (z : Quad) : Quad :=
  ⟨0,z.b,s.1*z.b-z.c,s.2.1*z.b-z.d⟩

variable {s : Axes} {r : Six} {z : Quad} {t : ℝ} {y : Curve} {U : Set Marking}

theorem drift_tangent (hc : chi s r = 0) (hz : r = Q s z) (ha : z.a = 0) :
    tangent s z (drift s z) = 0 := by
  obtain ⟨hu,hv⟩ := chi_coeffs hc
  obtain ⟨u,v,e⟩ := square_last hz
  rw [u,v,e] at hv
  funext i
  fin_cases i <;> simp [tangent,cross,rowsVector,polar,drift,ha] <;>
    linarith only [hv,congrArg (fun a : ℝ => a*z.b^2) hu]

theorem Curve.chi_infinite (hz : y.atRow t = Q y.axes z)
    (hp : y.atRow t 0 = 0) (hc : chi y.axes (y.atRow t) = 0) : y.markings.Infinite := by
  obtain ⟨_,ha,hb⟩ := square_first hz
  rw [first_zero hp hz,mul_zero,zero_mul] at ha hb
  apply Set.infinite_of_injective_forall_mem
    (f:=fun n : ℕ => (some t,rebuild y.axes (y.atRow t) (n+1)))
  · intro n m h
    have he := congrArg (fun p : Marking => p.2.b) h
    simpa [rebuild] using he
  intro n
  have hn : 0 < (n:ℝ)+1 := by positivity
  refine ⟨rebuild_square hp ha hb hn ?_,.inr ⟨rfl,.inl hn⟩⟩
  rw [IsRoot,hc,eval_zero]

theorem Curve.chi_nonzero (hu : y.controlled U) (hz : (some t,z) ∈ U)
    (hp : y.atRow t 0 = 0) : chi y.axes (y.atRow t) ≠ 0 := by
  have hm : y.atRow t = Q y.axes z ∧ oriented z := hu.1 hz
  intro hc
  rcases hu.2 with hf|hr
  · exact Curve.chi_infinite hm.1 hp hc hf
  have he : rigid y.axes z (y.velocity t) := (hr hz).2
  have hd := he.kernel (drift_tangent hc hm.1 (first_zero hp hm.1))
  exact (Curve.zero_positive hu hz hp).ne' (congrArg Quad.b hd)

end
end StructureCompetition.SevenMarks
