module

public import StructureCompetition.Intrinsic.ClosedBalls

/-! Eliminate auxiliary distances by their order cuts. A nearest point is unnecessary. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection
noncomputable section

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
  [AddCommGroup W] [Module ℝ W]

lemma Balls.ge (h : Balls E) {x y : W → E} {a : W → ℝ}
    (hx : PMap x) (hy : PMap y) (ha : IsPoly a) :
    Semi (fun w => a w ≤ dist (x w) (y w)) := by
  have ht : IsPoly (fun z : W × ℝ => z.2) := PMap.snd.scalar
  refine ((h.le (hx.comp PMap.fst) (hy.comp PMap.fst) ht).imp
    ((ha.comp PMap.fst).le ht)).forall_vector.congr ?_
  intro w
  exact ⟨fun k => k _ le_rfl,fun k _ h' => k.trans h'⟩

lemma Balls.graph (h : Balls E) {x y : W → E} {a : W → ℝ}
    (hx : PMap x) (hy : PMap y) (ha : IsPoly a) :
    Semi (fun w => a w = dist (x w) (y w)) :=
  ((h.ge hx hy ha).and (h.le hx hy ha)).congr fun _ => le_antisymm_iff.symm

variable [FiniteDimensional ℝ E] {s : Set E}

lemma Balls.inf_lower (h : Balls E) (hs : Semi (fun x => x ∈ s)) (hne : s.Nonempty)
    {x : W → E} {a : W → ℝ} (hx : PMap x) (ha : IsPoly a) :
    Semi (fun w => a w ≤ Metric.infDist (x w) s) := by
  have hy : PMap (fun z : W × E => z.2) := PMap.snd
  refine ((hs.preimage hy).imp
    (h.ge (hx.comp PMap.fst) hy (ha.comp PMap.fst))).forall_vector.congr ?_
  intro w
  exact ⟨fun k => (Metric.le_infDist hne).mpr (fun {y} => k y),
    fun k _ hy' => (Metric.le_infDist hne).mp k hy'⟩

theorem Balls.cap_graph (h : Balls E) (hs : Semi (fun x => x ∈ s)) (hne : s.Nonempty)
    {x : W → E} {a : W → ℝ} (hx : PMap x) (ha : IsPoly a) :
    Semi (fun w => a w = min 1 (Metric.infDist (x w) s)) := by
  have h₁ := ((ha.le (IsPoly.const 1)).and (h.inf_lower hs hne hx ha))
  have ht : IsPoly (fun z : W × ℝ => z.2) := PMap.snd.scalar
  have h₂ := ((ht.le (IsPoly.const 1)).and
    (h.inf_lower hs hne (hx.comp PMap.fst) ht)).imp (ht.le (ha.comp PMap.fst))
  refine (h₁.and h₂.forall_vector).congr ?_
  intro w
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact le_antisymm (le_min h1 h2) (h3 _ ⟨min_le_left _ _,min_le_right _ _⟩)
  intro he
  exact ⟨le_min_iff.mp he.le,fun _ h' => (le_min_iff.mpr h').trans he.ge⟩

end
end StructureCompetition.Intrinsic
