module

public import ExpandingCone
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Tactic.Choose

@[expose] public section

/-! A countable collection of smooth extensions suffices for piecewise updates.
The extension is only required to describe the trajectory eventually. The
finite-time laws must be absolutely continuous; we do not assume the desired
zero-probability conclusion or a density of the limiting state. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
namespace MAIS.Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {A : E →L[ℝ] E} {F : E → E} {z : E}

theorem unstable_coordinate (hs : A.toLinearMap.IsSymmetric)
    {w : E} (hw : ⟪w,w⟫ < ⟪w,A w⟫) :
    ∃ i : Fin (Module.finrank ℝ E), 1 < ‖hs.eigenvalues rfl i‖ := by
  let b := hs.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  by_contra! h
  apply hw.not_ge
  rw [← b.sum_inner_mul_inner w (A w), ← b.sum_inner_mul_inner w w]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : hs.eigenvalues rfl i ≤ 1 := (le_abs_self _).trans (h i)
  have he : b.repr (A w) i = hs.eigenvalues rfl i * b.repr w i :=
    hs.eigenvectorBasis_apply_self_apply rfl w i
  rw [real_inner_comm (b i) w, ← b.repr_apply_apply, ← b.repr_apply_apply, he]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (b.repr w i))]

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem symmetric_trap_null (hf : HasStrictFDerivAt F A z)
    (hs : A.toLinearMap.IsSymmetric) {w : E} (hw : ⟪w,w⟫ < ⟪w,A w⟫) :
    ∃ U ∈ 𝓝 z, μ (trapped F U) = 0 := by
  let n := Module.finrank ℝ E
  let b := hs.eigenvectorBasis (n := n) rfl
  let C : E ≃L[ℝ] (Fin n → ℝ) :=
    (b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)).toContinuousLinearEquiv
  obtain ⟨i,hi⟩ := unstable_coordinate hs hw
  exact diagonal_trap_null μ (C := C) hf (fun v k =>
    hs.eigenvectorBasis_apply_self_apply rfl v k) hi

def unstable (F : E → E) (z : E) : Prop :=
  ∃ A : E →L[ℝ] E, HasStrictFDerivAt F A z ∧ A.toLinearMap.IsSymmetric ∧
    ∃ w : E, ⟪w,w⟫ < ⟪w,A w⟫

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {X : ℕ → Ω → E}

def follows (X : ℕ → Ω → E) (F : E → E) (ω : Ω) : Prop :=
  ∀ᶠ n in atTop, X (n+1) ω = F (X n ω)

/-- Single-map transfer with no regularity required of the map outside the
neighborhoods of possible limits. -/
theorem avoid_one (hX : ∀ n, AEMeasurable (X n) ν)
    (hac : ∀ n, ν.map (X n) ≪ μ) (F : E → E) :
    ν {ω | follows X F ω ∧ ∃ z, unstable F z ∧
      Tendsto (fun n => X n ω) atTop (𝓝 z)} = 0 := by
  letI := FiniteDimensional.proper ℝ E
  let S := {z | unstable F z}
  have localTrap (z : S) : ∃ U ∈ 𝓝 z.val, μ (trapped F U) = 0 := by
    obtain ⟨A,hf,hs,w,hw⟩ := z.property
    exact symmetric_trap_null μ hf hs hw
  choose U hu ht using localTrap
  obtain ⟨t,hct,hcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun z : S => interior (U z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨z,hz⟩)⟩)
  have hn : ν (⋃ a ∈ t, ⋃ n : ℕ, (X n) ⁻¹' trapped F (U a)) = 0 := by
    apply (measure_biUnion_null_iff hct).mpr
    intro a _
    apply measure_iUnion_null_iff.mpr
    intro n
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply (hX n) _).trans_eq (hac n (ht a)))
  refine measure_mono_null ?_ hn
  rintro ω ⟨hf,z,hz,hlim⟩
  obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (hcover hz)
  have he : ∀ᶠ n in atTop, X n ω ∈ U a := hlim (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hf)
  refine mem_iUnion₂.mpr ⟨a,hat,mem_iUnion.mpr ⟨N,?_⟩⟩
  have hstep (k : ℕ) : F^[k] (X N ω) = X (N+k) ω := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (hN (N+k) (Nat.le_add_right _ _)).2.symm
  intro k
  rw [hstep]
  exact (hN (N+k) (Nat.le_add_right _ _)).1

/-- Countably many eventual masks or smooth charts. No limit density,
countability of saddles, or uniform spectral gap over saddles is required. -/
theorem avoid_countable {ι : Type*} [Countable ι] (G : ι → E → E)
    (hX : ∀ n, AEMeasurable (X n) ν)
    (hac : ∀ n, ν.map (X n) ≪ μ) :
    ν {ω | ∃ i, follows X (G i) ω ∧ ∃ z, unstable (G i) z ∧
      Tendsto (fun n => X n ω) atTop (𝓝 z)} = 0 := by
  rw [Set.setOf_exists]
  exact measure_iUnion_null_iff.mpr (fun i => avoid_one μ hX hac (G i))

#print axioms symmetric_trap_null
#print axioms avoid_countable
end MAIS.Cone
