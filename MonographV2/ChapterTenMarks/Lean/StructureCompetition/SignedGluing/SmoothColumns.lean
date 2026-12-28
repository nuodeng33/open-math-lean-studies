module

public import StructureCompetition.SignedGluing.LinearFrame

/-!
# Smooth matrices from their columns

SIGNED-GLUING.md §3. In finite dimension one can check the
coefficient frame on fixed vectors, then differentiate the left inverse
on the open set where the compressed matrix is a unit.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem smooth_columns {f : E → V →L[ℝ] W}
    (h : ∀ v, ContDiffAt ℝ 1 (fun y => f y v) x) : ContDiffAt ℝ 1 f x := by
  let b := Module.finBasis ℝ V
  let L (i : Fin (finrank ℝ V)) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ V W (LinearMap.toContinuousLinearMap (b.coord i))
  have he : f = fun y => ∑ i, L i (f y (b i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    change f y v = ContinuousLinearMap.apply ℝ W v (∑ i, L i (f y (b i)))
    rw [map_sum]
    change f y v = ∑ i, (b.repr v) i • f y (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  exact ContDiffAt.sum fun i _ => (L i).contDiff.contDiffAt.comp x (h (b i))

theorem SmoothPrefix.linear (h : SmoothPrefix x P) :
    ContDiffAt ℝ 1 (fun y => linearFrame (P y)) x :=
  smooth_columns (fun v => h.frame_smooth (v:=fun _ => v) contDiffAt_const)

theorem SmoothPrefix.compress (h : SmoothPrefix x P) (L : Retract) :
    ContDiffAt ℝ 1 (fun y => compression L (P y)) x :=
  contDiffAt_const.clm_comp h.linear

theorem SmoothPrefix.decode (h : SmoothPrefix x P) {L : Retract}
    (hu : IsUnit (compression L (P x))) {u : E → Ambient} (hf : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => decodeFrame L (P y) (u y)) x := by
  have hi : ContDiffAt ℝ 1 Ring.inverse (compression L (P x)) := by
    obtain ⟨a,ha⟩ := hu
    rw [← ha]
    exact contDiffAt_ringInverse ℝ a
  exact (hi.comp x (h.compress L)).clm_apply (L.contDiff.contDiffAt.comp x hf)

end
end StructureCompetition.SignedGluing
