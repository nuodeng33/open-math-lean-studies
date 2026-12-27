module

public import StructureCompetition.PencilSelection.RationalPath

/-!
# Coefficient paths with one certified endpoint

PAIR-OBSTRUCTION.md §6. Keep continuity at the given output
independent of regularity at the nearby feasible example. Only
the latter endpoint is used in the exclusion of repeated zeros.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure ArcScalar (f : ℝ → ℝ) : Prop where
  rat : RationalAtOne f
  cont : ContinuousAt f 0

def PathRows (p : ℝ → ℝ[X]) := ∀ n, ArcScalar (fun t => (p t).coeff n)

variable {p q : ℝ → ℝ[X]} {f g : ℝ → ℝ}

theorem along_const (a : ℝ) : ArcScalar (fun _ => a) := ⟨rat_const _,continuousAt_const⟩
theorem along_id : ArcScalar (fun t => t) := ⟨rat_id,continuousAt_id⟩

theorem ArcScalar.congr (hf : ArcScalar f) (he : ∀ x, f x = g x) : ArcScalar g := funext he ▸ hf

theorem ArcScalar.add (hf : ArcScalar f) (hg : ArcScalar g) : ArcScalar (fun t => f t+g t) :=
  ⟨hf.rat.add hg.rat,hf.cont.add hg.cont⟩

theorem ArcScalar.mul (hf : ArcScalar f) (hg : ArcScalar g) : ArcScalar (fun t => f t*g t) :=
  ⟨hf.rat.mul hg.rat,hf.cont.mul hg.cont⟩

theorem ArcScalar.sub (hf : ArcScalar f) (hg : ArcScalar g) : ArcScalar (fun t => f t-g t) :=
  (hf.add ((along_const (-1)).mul hg)).congr (fun _ => by ring)

theorem ArcScalar.inv (hf : ArcScalar f) (h₀ : f 0 ≠ 0) (h₁ : f 1 ≠ 0) :
    ArcScalar (fun t => (f t)⁻¹) := ⟨hf.rat.inv h₁,hf.cont.inv₀ h₀⟩

theorem path_const (p : ℝ[X]) : PathRows (fun _ => p) := fun _ => along_const _

theorem PathRows.add (hp : PathRows p) (hq : PathRows q) : PathRows (fun t => p t+q t) :=
  fun n => ((hp n).add (hq n)).congr (fun _ => (coeff_add ..).symm)

theorem PathRows.sub (hp : PathRows p) (hq : PathRows q) : PathRows (fun t => p t-q t) :=
  fun n => ((hp n).sub (hq n)).congr (fun _ => (coeff_sub ..).symm)

theorem PathRows.mul (hp : PathRows p) (hq : PathRows q) : PathRows (fun t => p t*q t) := by
  intro n
  simp only [coeff_mul]
  refine ⟨rat_sum _ (fun i _ => ((hp i.1).mul (hq i.2)).rat),?_⟩
  exact tendsto_finsetSum _ (fun i _ => ((hp i.1).mul (hq i.2)).cont.tendsto)

theorem PathRows.scale (hp : PathRows p) (hf : ArcScalar f) :
    PathRows (fun t => C (f t)*p t) :=
  fun n => (hf.mul (hp n)).congr (fun _ => (coeff_C_mul ..).symm)

theorem PathRows.limit (hp : PathRows p) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    CoeffLimit (fun n => p (u n)) (p 0) :=
  fun i => (hp i).cont.tendsto.comp hu

def blend (a b t : ℝ) := (1-t)*a+t*b

theorem blend_left (a b : ℝ) : blend a b 0 = a := by simp [blend]
theorem blend_right (a b : ℝ) : blend a b 1 = b := by simp [blend]

theorem along_blend (a b : ℝ) : ArcScalar (blend a b) :=
  (((along_const 1).sub along_id).mul (along_const a)).add (along_id.mul (along_const b))

end
end StructureCompetition.PencilSelection
