module

public import StructureCompetition.Intrinsic.Infimum
public import StructureCompetition.Intrinsic.ProperModel

/-! The distance to a varying semialgebraic fiber, including the empty fiber. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry Metric
variable {E W Y : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem model_balls (n : ℕ) : Balls (Model n) := by
  let A := (Model n × Model n) × ℝ
  have hd : IsPoly (fun z : A => z.2) := PMap.snd.scalar
  have hx : PMap (fun z : A => z.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun z : A => z.1.2) := PMap.snd.comp PMap.fst
  have h : Semi (fun z : A => ∀ i, dist (z.1.1 i) (z.1.2 i) ≤ z.2) :=
    Semi.all_finite (p := fun (i : Fin n) (z : A) => dist (z.1.1 i) (z.1.2 i) ≤ z.2)
      (fun i => balls_real.le ((PMap.proj i).comp hx) ((PMap.proj i).comp hy) hd)
  exact (((IsPoly.const 0).le hd).and h).congr fun z =>
    ⟨fun ⟨hp,hz⟩ => (dist_pi_le_iff hp).mpr hz,fun hz =>
      ⟨dist_nonneg.trans hz,(dist_pi_le_iff (dist_nonneg.trans hz)).mp hz⟩⟩

variable {S : E → Set Y} {p : W → E} {x : W → Y} {a : W → ℝ}

lemma Balls.family_lower (b : Balls Y) (h : Semi (fun v : E × Y => v.2 ∈ S v.1))
    (hp : PMap p) (hx : PMap x) (ha : IsPoly a) :
    Semi (fun w => a w ≤ infDist (x w) (S (p w))) := by
  have hy : PMap (fun z : W × Y => z.2) := PMap.snd
  have member := h.preimage ((hp.comp PMap.fst).prod hy)
  have every := (member.imp
    (b.ge (hx.comp PMap.fst) hy (ha.comp PMap.fst))).forall_vector
  have some := member.exists_vector
  refine ((some.imp every).and (some.neg.imp (ha.le (IsPoly.const 0)))).congr ?_
  intro w
  rcases Set.eq_empty_or_nonempty (S (p w)) with he|he
  · simp [he,Metric.infDist_empty]
  have hn : ∃ y, y ∈ S (p w) := he
  simp only [hn,true_implies,not_true_eq_false,false_implies,and_true]
  exact ⟨fun f => (Metric.le_infDist he).mpr (fun {y} => f y),
    fun h' _ hy' => (Metric.le_infDist he).mp h' hy'⟩

lemma Balls.family_graph (b : Balls Y) (h : Semi (fun v : E × Y => v.2 ∈ S v.1))
    (hp : PMap p) (hx : PMap x) (ha : IsPoly a) :
    Semi (fun w => a w = infDist (x w) (S (p w))) := by
  have ht : IsPoly (fun z : W × ℝ => z.2) := PMap.snd.scalar
  have h₁ := b.family_lower h hp hx ha
  have h₂ := b.family_lower h (hp.comp PMap.fst) (hx.comp PMap.fst) ht
  refine (h₁.and (h₂.imp (ht.le (ha.comp PMap.fst))).forall_vector).congr ?_
  exact fun _ => ⟨fun ⟨le,lb⟩ => le_antisymm le (lb _ le_rfl),
    fun eq => ⟨eq.le,fun _ le => le.trans eq.ge⟩⟩

end
end StructureCompetition.Intrinsic
