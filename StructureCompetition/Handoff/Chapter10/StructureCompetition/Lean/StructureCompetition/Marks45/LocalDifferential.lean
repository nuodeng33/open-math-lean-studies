module

public import StructureCompetition.Marks45.Regularity

/-!
# Local inverse identities give a regular coordinate change

NIL-PHYSICAL-44.md §3. The criterion uses the full derivative and
transfers regularity of an arbitrary output through a change of variables.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E B Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → B} {g : B → E} {x : E}

theorem inverse_derivatives (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) (hr : f ∘ g =ᶠ[𝓝 (f x)] id) :
    ∃ L : E ≃L[ℝ] B, HasFDerivAt f L.toContinuousLinearMap x ∧
      HasFDerivAt g L.symm.toContinuousLinearMap (f x) := by
  have hx : g (f x) = x := hl.eq_of_nhds
  have ha := fderiv_comp x hg hf
  rw [hl.fderiv_eq,fderiv_id] at ha
  have hb := fderiv_comp (f x) (show DifferentiableAt ℝ f (g (f x)) by rwa [hx]) hg
  rw [hx,hr.fderiv_eq,fderiv_id] at hb
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap _ _ hb.symm ha.symm,
    hf.hasFDerivAt,hg.hasFDerivAt⟩

theorem change_regular (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) (hr : f ∘ g =ᶠ[𝓝 (f x)] id) (u : B → Y) :
    Regular (u ∘ f) x ↔ Regular u (f x) := by
  obtain ⟨L,ha,hb⟩ := inverse_derivatives hf hg hl hr
  constructor
  · rintro ⟨M,hM⟩
    have hx : g (f x) = x := hl.eq_of_nhds
    have hd : HasFDerivAt (u ∘ f) M.toContinuousLinearMap (g (f x)) := by rwa [hx]
    have he : u =ᶠ[𝓝 (f x)] (u ∘ f) ∘ g := hr.mono fun _ h => congrArg u h.symm
    exact ⟨L.symm.trans M,(hd.comp (f x) hb).congr_of_eventuallyEq he⟩
  rintro ⟨M,hM⟩
  exact ⟨L.trans M,hM.comp x ha⟩

end
end StructureCompetition.Marks45
