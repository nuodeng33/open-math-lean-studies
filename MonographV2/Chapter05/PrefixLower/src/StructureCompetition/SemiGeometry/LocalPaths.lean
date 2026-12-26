module

public import StructureCompetition.SemiGeometry.Curve

/-! Relative local path connectedness for arbitrary semialgebraic subsets. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {S T : Set E} {x : E}

lemma near_paths (h : Covered Piece T) (hs : T ⊆ S) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, y ∈ T → JoinedIn S x y := by
  induction h with
  | empty => simp
  | @single U hu =>
    by_cases hc : x ∈ closure U
    · obtain ⟨v,hv,hv'⟩ := closure_path hu.1 hc hs hx
      exact Eventually.of_forall fun y hy => hv'.trans ((hu.2.joinedIn _ hv _ hy).mono hs)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    exact fun h => (hy (subset_closure h)).elim
  | union _ _ i j =>
    filter_upwards [i (subset_union_left.trans hs),j (subset_union_right.trans hs)] with y hy hy'
    exact fun h => h.elim hy hy'

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma lift_path (hs : T ⊆ S) {U : Set S} (hu : ∀ z : S, z.val ∈ T → z ∈ U)
    {v w : S} (hv : v.val ∈ T) (hw : w.val ∈ T)
    (hp : JoinedIn T v.val w.val) : JoinedIn U v w := by
  obtain ⟨p⟩ := (joinedIn_iff_joined hv hw).mp hp
  refine ⟨p.map (continuous_inclusion hs),?_⟩
  intro r
  exact hu _ (p r).property

theorem locally_path_connected (h : Semi (fun z => z ∈ S)) : LocallyPathConnectedSpace S := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  rintro ⟨x,hx⟩ U ho hu
  have hn := ho.mem_nhds hu
  rw [nhds_subtype_eq_comap,mem_comap] at hn ⊢
  obtain ⟨V,hv,hV⟩ := hn
  obtain ⟨r,hr,hh⟩ := gap_small hv
  let T := {y ∈ S | gap y x < r}
  have hT : Semi (fun z => z ∈ T) :=
    h.and (semi_gap PMap.id (PMap.const x) (IsPoly.const r))
  have hs : T ⊆ S := fun _ hy => hy.1
  have hx' : x ∈ T := ⟨hx,by rwa [gap_self]⟩
  have ha := near_paths (path_cover hT) Subset.rfl hx'
  refine ⟨_,inter_mem (gap_nhds hr) ha,?_⟩
  intro v h'
  have hw : v.val ∈ T := ⟨v.property,h'.1⟩
  exact lift_path hs (fun z hz => hV (hh z.val hz.2)) hx' hw (h'.2 hw)

end

end StructureCompetition.SemiGeometry
