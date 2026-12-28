module

public import StructureCompetition.ProjectionBands.Slice
public import StructureCompetition.ProjectionBands.Compact
public import StructureCompetition.ProjectionBands.Minimum

/-! Eliminate the comparison threshold to obtain the graph of the selected minimum. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma best_semi (p : Param E) (a b : Slice E) :
    Semi (fun z : E × ℝ => Best (p.map (point z.1)) (a.val z.1) (b.val z.1) z.2) := by
  have g : PMap (fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) :=
    (PMap.fst.comp PMap.fst).prod PMap.snd
  have s : Semi (fun z : E × ℝ => z.2 ∈ Icc (a.val z.1) (b.val z.1)) :=
    a.lower.and b.upper
  have h : IsPoly (fun z : (E × ℝ) × ℝ => (value (point z.1.1) z.1.2 p)^2) :=
    ((poly_value p).comp PMap.fst).pow 2
  exact s.and (((s.preimage g).imp (h.le (((poly_value p).comp g).pow 2))).forall_real)

theorem choose_slice (p : Param E) (a b : Slice E) (hab : ∀ x, a.val x ≤ b.val x)
    (safe : ∀ x, ∀ t ∈ Ioo (a.val x) (b.val x),
      (derivative (p.map (point x))).eval t ≠ 0) :
    ∃ s : Slice E, ∀ x, ∀ y ∈ Icc (a.val x) (b.val x),
      value (point x) y p = 0 → s.val x = y := by
  choose f hf using fun x => best_exists (p.map (point x)) (hab x)
  have pick (x : E) (y : ℝ) :
      f x = y ↔ Best (p.map (point x)) (a.val x) (b.val x) y :=
    ⟨fun h => h ▸ hf x,fun h => (hf x).unique h (safe x)⟩
  have hc : Continuous f := moving_min a.continuous b.continuous ((value_joint p).pow 2) hab pick
  have hs : Semi (fun z : E × ℝ => f z.1 = z.2) :=
    (best_semi p a b).congr fun _ => (pick _ _).symm
  refine ⟨Slice.ofGraph f hc hs,fun x y hy hz => (pick x y).mpr ⟨hy,?_⟩⟩
  intro t _
  change (value (point x) y p)^2 ≤ _
  rw [hz,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end
end StructureCompetition.ProjectionBands
