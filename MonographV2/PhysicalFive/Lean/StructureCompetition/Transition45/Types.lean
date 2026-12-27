module

public import StructureCompetition.Transition45.Packet

/-! The exact admissibility tests are pulled back along the inverse branches. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y] {p : P} {x : X}
    {F : P × X → Y} {G : Set (P × X)} {U : Set X}
    {b : I → P → X} {V : P → I → Prop} {R : P → Prop}

variable {r : P → X}

theorem Branch.regular_packet [CompleteSpace X] (h : Branch F 0 p x r)
    (ha : AnalyticAt ℝ r p) (ok : G ∈ 𝓝 (p,x)) :
    Packet F G p x (fun _ : Unit => r) (fun _ _ => True) (fun _ => True) := by
  refine ⟨fun _ => h.start,fun _ => h.cont,?_,?_,?_,?_⟩
  · exact ((h.graph.eventually ok).and h.solves).mono fun _ hz _ _ => hz
  · exact Eventually.of_forall fun _ _ _ _ _ _ => Subsingleton.elim _ _
  · exact ha.eventually_analyticAt.mono fun _ hz _ _ => hz
  exact h.unique.mono fun _ hz _ _ hh => ⟨(),trivial,hz hh⟩

theorem Branch.disc_packet [CompleteSpace X] (h : Branch F 0 p x r)
    (ha : AnalyticAt ℝ r p) (D : P × X → ℝ)
    (ok : ∀ᶠ z in 𝓝 (p,x), z ∈ G ↔ 0 < D z) :
    Packet F G p x (fun _ : Unit => r)
      (fun q _ => 0 < D (q,r q)) (fun _ => True) := by
  refine ⟨fun _ => h.start,fun _ => h.cont,?_,?_,?_,?_⟩
  · filter_upwards [h.graph.eventually ok,h.solves] with q iff root
    exact fun _ vis => ⟨iff.mpr vis,root⟩
  · exact Eventually.of_forall fun _ _ _ _ _ _ => Subsingleton.elim _ _
  · exact ha.eventually_analyticAt.mono fun _ hz _ _ => hz
  filter_upwards [h.unique,ok] with z uniq iff
  intro _ yes root
  refine ⟨(),?_,uniq root⟩
  rw [uniq root]
  exact iff.mp yes

variable {Z : Type*} [NormedAddCommGroup Z] {H : P × X → Z}
    {w : P → ℝ} {s : Bool → P → X}

theorem Sheets.packet (h : Sheets H p x w s) (ok : G ∈ 𝓝 (p,x)) :
    Packet H G p x s (fun q _ => 0 < w q) (fun q => w q ≠ 0) := by
  refine ⟨h.through,h.cont,?_,?_,?_,?_⟩
  · have g : ∀ᶠ q in 𝓝 p, ∀ i, (q,s i q) ∈ G :=
      eventually_all.mpr fun i => (h.tendsto i).eventually ok
    exact (g.and h.exists_near).mono fun _ hz i hp => ⟨hz.1 i,hz.2 hp.le i⟩
  · exact h.split.mono fun _ hz _ _ hp _ he => (hz hp).1 he
  · exact h.split.mono fun _ hz i hp => (hz hp).2 i
  filter_upwards [h.covers] with z hz
  intro ne _ hit
  obtain ⟨hpos,i,hi⟩ := hz hit
  exact ⟨i,lt_of_le_of_ne hpos ne.symm,hi⟩

end
end StructureCompetition.Transition45
