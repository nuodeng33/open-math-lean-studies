module

public import StructureCompetition.SignedGluing.WeakWitness

/-!
# Differentiating the full polynomial lift of a coefficient vector

SIGNED-GLUING.md §4. The product calculation uses the entire two
readouts. Finite-coordinate interpolation is evaluated only at inputs
from the stated degree caps.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

variable {v : E → Ambient} {p q : E → ℝ[X]}

theorem SmoothRows.sub (hp : SmoothRows x p) (hq : SmoothRows x q) :
    SmoothRows x (fun y => p y - q y) := by
  intro i
  simp only [coeff_sub]
  exact (hp i).sub (hq i)

theorem smooth_unpack (h : ContDiffAt ℝ 1 v x) : SmoothRows x (fun y => unpack (v y)) := by
  intro i
  simp only [coeff_unpack]
  by_cases hi : i < 65
  · simp only [dite_eq_left hi]
    exact (EuclideanSpace.proj (𝕜:=ℝ) (⟨i,hi⟩ : Fin 65)).contDiff.contDiffAt.comp x h
  simp only [dite_eq_right hi]
  exact contDiffAt_const

theorem SmoothRows.read_old (hp : SmoothRows x p) :
    ContDiffAt ℝ 1 (fun y => oldVector (p y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 4
  · exact hp 8
  exact hp 12

theorem smooth_interpolation {s t : E → ℝ} (hs : ContDiffAt ℝ 1 s x)
    (ht : ContDiffAt ℝ 1 t x) (hn : s x ≠ t x) (hp : SmoothRows x p) (hq : SmoothRows x q) :
    SmoothRows x (fun y => recoverF (s y) (t y) (p y) (q y)) ∧
    SmoothRows x (fun y => recoverG (s y) (t y) (p y) (q y)) := by
  have hg := (hq.sub hp).scale ((ht.sub hs).inv (sub_ne_zero.mpr hn.symm))
  exact ⟨hp.sub (hg.scale hs),hg⟩

end
end StructureCompetition.SignedGluing
