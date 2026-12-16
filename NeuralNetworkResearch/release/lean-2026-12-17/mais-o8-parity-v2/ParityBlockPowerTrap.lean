import ParitySameNearSpectrum

/-! Finite derivative powers supply valid cone constants in the user's original
volume even when a complementary real block is non-diagonalizable. -/
noncomputable section
namespace MAIS.Cone
open Set Filter MeasureTheory Function
open scoped Topology
set_option maxRecDepth 4096

variable {E U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

theorem localTrap_of_iterate (μ : Measure E) {f : E → E} {w : E} (n : ℕ)
    (H : LocalTrap μ f^[n] w) : LocalTrap μ f w := by
  obtain ⟨W,hW,h0⟩ := H
  refine ⟨W,hW,measure_mono_null ?_ h0⟩
  intro x hx
  change ∀ k, (f^[n])^[k] x ∈ W
  intro k
  rw [←Function.iterate_mul]
  exact hx (n*k)

theorem localTrap_of_block_power (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {A : E →L[ℝ] E} {w : E} (hf : HasStrictFDerivAt f A w)
    (hfix : f w=w) (C : E ≃L[ℝ] (U × V)) {n : ℕ} {l r : ℝ}
    (hgap : max 1 l<r) (hl : 0≤l)
    (hlo : ∀ x : U × V, ‖(C ((A^n) (C.symm x))).1‖ ≤ l*‖x.1‖)
    (hhi : ∀ x : U × V, r*‖x.2‖ ≤ ‖(C ((A^n) (C.symm x))).2‖)
    (v : V) (hv : v ≠ 0) : LocalTrap μ f w := by
  apply localTrap_of_iterate μ n
  let F := fun x : U × V => C (f^[n] (C.symm x))
  let D := C.toContinuousLinearMap.comp ((A^n).comp C.symm.toContinuousLinearMap)
  haveI : (μ.map C).IsAddHaarMeasure := C.isAddHaarMeasure_map μ
  have hF : HasStrictFDerivAt F D (C w) := by
    have hh : HasStrictFDerivAt f^[n] (A^n) (C.symm (C w)) := by simpa using hf.iterate hfix n
    have h0 := hh.comp (C w) (C.symm.toContinuousLinearMap.hasStrictFDerivAt (x:=C w))
    have h1 := (C.toContinuousLinearMap.hasStrictFDerivAt (x:=f^[n] (C.symm (C w)))).comp (C w) h0
    simpa [D,F,Function.comp_apply] using h1
  apply localTrap_pull μ C _ w
  apply block_trap_null (μ.map C) hF hgap hl (fun x => ?_) (fun x => ?_) v hv
  · exact hlo x
  · exact hhi x

#print axioms localTrap_of_block_power
end MAIS.Cone
