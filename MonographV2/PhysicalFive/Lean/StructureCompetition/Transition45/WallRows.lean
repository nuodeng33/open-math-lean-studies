module

public import StructureCompetition.Transition45.Discriminant

/-! A nonzero determinant is unchanged as a rank test after independent sign and unit rescalings. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric
variable {q : P} {V : Set (P × Shape)} {r : ℝ} {σ : Signs}

theorem four_independent (M : Fin 4 → Shape → ℝ) (d : Fin 4 → ℝ)
    (ne : ∀ i, d i ≠ 0) (rank : ∀ v, (∀ i, M i v = 0) → v = 0)
    (rows : ∀ v i, fderiv ℝ W (p,x) (0,v) i = d i * M i v) : Regular W (p,x) := by
  let L := fderiv ℝ W (p,x) ∘L ContinuousLinearMap.inr ℝ P Shape
  have inj : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply rank
    intro i
    have he : fderiv ℝ W (p,x) (0,v) i = 0 := congrFun hv i
    rw [rows] at he
    exact (mul_eq_zero.mp he).resolve_left (ne _)
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)),rfl⟩

theorem rows_stationary (h : AnalyticAt ℝ W (p,x)) {v : P}
    (hz : ∀ i, fderiv ℝ (fun z => W z i) (p,x) (v,0) = 0) :
    fderiv ℝ W (p,x) (v,0) = 0 := by
  funext i
  have eq := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp
    (p,x) h.hasStrictFDerivAt.hasFDerivAt).fderiv
  have he := hz i
  change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) ∘ W) (p,x) (v,0) = 0 at he
  rw [eq] at he
  exact he

end
end StructureCompetition.Transition45
