module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! A differentiable local section through a point forces full rank in equal dimensions. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology Module
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem rank_of_section (f : E → F) (g : F → E) (x : E) (y : F)
    (dim : finrank ℝ E = finrank ℝ F) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g y) (h : g y = x) (hr : ∀ᶠ z in 𝓝 y, f (g z) = z) :
    Function.Injective (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  have df : HasFDerivAt f L (g y) := by rw [h]; exact hf.hasFDerivAt
  have hj : HasFDerivAt id (L.comp (fderiv ℝ g y)) y :=
    (df.comp y hg.hasFDerivAt).congr_of_eventuallyEq (show id =ᶠ[𝓝 y] f ∘ g from
      hr.mono fun _ e => e.symm)
  have eq := hj.unique (hasFDerivAt_id y)
  have ont : Function.Surjective L.toLinearMap := fun v =>
    ⟨fderiv ℝ g y v, DFunLike.congr_fun eq v⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr ont

#print axioms rank_of_section
end
end Chapter10.WeakJacobian.Paper.SquareChart
