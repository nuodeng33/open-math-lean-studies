import Ch6Upper.Plane56SemiDistances

/-! Passing to a worst quartic error preserves definability. The argument
quantifies over the whole real axis, including both orientations and all
moving base vectors, before taking a section. -/
namespace Ch6Upper.Plane56.QuarticData
open Set Metric MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open StructureCompetition.RealProjection
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 1000000

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem threshold_of_open {f : E → ℝ}
    (s : Semi (fun x : E × ℝ => f x.1 < x.2)) :
    Semi (fun x : E × ℝ => f x.1 ≤ x.2) := by
  have pf : PMap (fun x : (E × ℝ) × ℝ => x.1) := PMap.fst
  have ps : PMap (fun x : (E × ℝ) × ℝ => x.2) := PMap.snd
  have h : Semi (fun x : (E × ℝ) × ℝ => x.1.2 < x.2 → f x.1.1 < x.2) :=
    ((PMap.snd.comp pf).scalar.lt ps.scalar).imp
      (s.preimage ((PMap.fst.comp pf).prod ps))
  refine h.forall_vector.congr fun x => ⟨?_,fun le r hr => le.trans_lt hr⟩
  exact fun t => le_of_not_gt fun bad => (lt_irrefl _) (t (f x.1) bad)

theorem graph_of_threshold {f : E → ℝ}
    (s : Semi (fun x : E × ℝ => f x.1 ≤ x.2)) :
    Semi (fun x : E × ℝ => f x.1 = x.2) := by
  have pf : PMap (fun x : (E × ℝ) × ℝ => x.1) := PMap.fst
  have ps : PMap (fun x : (E × ℝ) × ℝ => x.2) := PMap.snd
  have h : Semi (fun x : (E × ℝ) × ℝ => f x.1.1 ≤ x.2 → x.1.2 ≤ x.2) :=
    (s.preimage ((PMap.fst.comp pf).prod ps)).imp
      ((PMap.snd.comp pf).scalar.le ps.scalar)
  refine (s.and h.forall_vector).congr fun x => ?_
  exact ⟨fun a => a.1.antisymm (a.2 (f x.1) le_rfl),
    fun eq => ⟨eq.le,fun r hr => eq.ge.trans hr⟩⟩

theorem horizontal_threshold : Semi (fun x : Base × ℝ => eH56 x.1 ≤ x.2) :=
  threshold_of_open (f:=eH56) horizontal_lt

theorem sup_threshold (f : E → ℝ → ℝ)
    (hs : Semi (fun y : (E × ℝ) × ℝ => f y.1.1 y.1.2 < y.2))
    (hb : ∀ x, BddAbove (range (f x))) :
    Semi (fun x : E × ℝ => (⨆ a, f x.1 a) ≤ x.2) := by
  have weak := threshold_of_open (f:=fun z : E × ℝ => f z.1 z.2) hs
  have pf : PMap (fun y : (E × ℝ) × ℝ => y.1) := PMap.fst
  have ps : PMap (fun y : (E × ℝ) × ℝ => y.2) := PMap.snd
  have all : Semi (fun y : (E × ℝ) × ℝ => f y.1.1 y.2 ≤ y.1.2) :=
    weak.preimage (((PMap.fst.comp pf).prod ps).prod (PMap.snd.comp pf))
  refine all.forall_vector.congr fun x => ?_
  exact ⟨fun h => ciSup_le (f:=f x.1) h,
    fun h a => (le_ciSup (hb x.1) a).trans h⟩

theorem tilted_threshold : Semi (fun x : Base × ℝ => eL56 x.1 ≤ x.2) :=
  sup_threshold pointError tilted_lt eL56_bounded

theorem horizontal_graph : Semi (fun x : Base × ℝ => eH56 x.1 = x.2) :=
  graph_of_threshold (f:=eH56) horizontal_threshold

theorem tilted_graph : Semi (fun x : Base × ℝ => eL56 x.1 = x.2) :=
  graph_of_threshold (f:=eL56) tilted_threshold

theorem joint_graph : Semi (fun x : Base × ℝ =>
    (⨆ a : ℝ, infDist (pair x.1 a) jointBoundary56) = x.2) := by
  apply graph_of_threshold (f:=fun z => ⨆ a : ℝ, infDist (pair z a) jointBoundary56)
  refine (horizontal_threshold.or tilted_threshold).congr fun x => ?_
  rw [normalized_degree56_error]
  exact min_le_iff.symm

#print axioms horizontal_threshold
#print axioms tilted_threshold
#print axioms horizontal_graph
#print axioms tilted_graph
#print axioms joint_graph
end
end Ch6Upper.Plane56.QuarticData
