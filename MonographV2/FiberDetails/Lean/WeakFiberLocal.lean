import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The first coordinate of a local chart is the actual 43-row output map. -/
namespace StructureCompetition.PencilSelection.WeakFiber
open Module Filter Topology
open scoped ContDiff
noncomputable section

abbrev Target := Fin 43 → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Patch (f : E → Target) (p : E) : Prop :=
  Function.Surjective (fderiv ℝ f p) ∧ finrank ℝ (fderiv ℝ f p).ker = 2 ∧
  ∃ e : OpenPartialHomeomorph E (Target × (fderiv ℝ f p).ker),
    p ∈ e.source ∧ e p = (f p,0) ∧ (∀ q, (e q).1 = f q)

theorem patch_of_slice (f : E → Target) (s : Target → E) (x : Target)
    (dim : finrank ℝ E = 45)
    (hf : ContDiffAt ℝ ω f (s x))
    (hs : ContDiffAt ℝ ω s x)
    (hd : Function.Surjective (fderiv ℝ (f ∘ s) x)) :
    Patch f (s x) := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hdf := hf.differentiableAt hn
  have der := hf.hasStrictFDerivAt hdf.hasFDerivAt hn
  have onto : Function.Surjective (fderiv ℝ f (s x)) := by
    rw [fderiv_comp x hdf (hs.differentiableAt hn)] at hd
    exact Function.Surjective.of_comp hd
  have r : (fderiv ℝ f (s x)).range = ⊤ := LinearMap.range_eq_top.mpr onto
  have := FiniteDimensional.completeSpace ℝ E
  refine ⟨onto, ?_, der.implicitToOpenPartialHomeomorph f _ r,
    der.mem_implicitToOpenPartialHomeomorph_source r,
    der.implicitToOpenPartialHomeomorph_self r, der.implicitToOpenPartialHomeomorph_fst r⟩
  have he := (fderiv ℝ f (s x)).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (fderiv ℝ f (s x)).range + finrank ℝ (fderiv ℝ f (s x)).ker = _ at he
  rw [r,finrank_top,dim] at he
  have hc : finrank ℝ Target = 43 := by simp [Target]
  omega

def weight (r : ℝ) : Target →L[ℝ] Target :=
  ContinuousLinearMap.pi (fun i => (r^(44-i.val)) • ContinuousLinearMap.proj i)

theorem weight_apply (r : ℝ) (y : Target) (i : Fin 43) :
    weight r y i = r^(44-i.val)*y i := rfl

theorem weight_onto {r : ℝ} (hr : r ≠ 0) : Function.Surjective (weight r) := by
  intro y
  refine ⟨weight r⁻¹ y,?_⟩
  funext i
  rw [weight_apply,weight_apply,← mul_assoc,← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]

theorem patch_weight (f : E → Target) (s : Target → E) (x : Target)
    (g : Target → Target) (r : ℝ) (hr : r ≠ 0)
    (dim : finrank ℝ E = 45)
    (hf : ContDiffAt ℝ ω f (s x))
    (hs : ContDiffAt ℝ ω s x)
    (hg : DifferentiableAt ℝ g x) (hi : (fderiv ℝ g x).IsInvertible)
    (he : f ∘ s = weight r ∘ g) :
    Patch f (s x) := by
  apply patch_of_slice f s x dim hf hs
  rw [he,fderiv_comp x (weight r).differentiableAt hg,ContinuousLinearMap.fderiv]
  obtain ⟨L,hL⟩ := hi
  rw [← hL]
  exact (weight_onto hr).comp L.surjective

end
end StructureCompetition.PencilSelection.WeakFiber
