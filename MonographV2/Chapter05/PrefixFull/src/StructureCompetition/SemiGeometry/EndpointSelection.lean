module

public import StructureCompetition.SemiGeometry.Neighborhoods

/-! Extracting a continuous family of nearby witnesses down to a missing endpoint. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

lemma Covered.near {X : Type*} [TopologicalSpace X] {P : Set X → Prop}
    {S : Set X} {x : X} (h : Covered P S) (hx : x ∈ closure S) :
    ∃ A ⊆ S, P A ∧ x ∈ closure A := by
  induction h with
  | empty => simp at hx
  | single hp => exact ⟨_,Subset.rfl,hp,hx⟩
  | union _ _ i j =>
    rw [closure_union] at hx
    rcases hx with h|h
    · obtain ⟨A,ha,hp,hc⟩ := i h
      exact ⟨A,ha.trans subset_union_left,hp,hc⟩
    obtain ⟨A,ha,hp,hc⟩ := j h
    exact ⟨A,ha.trans subset_union_right,hp,hc⟩

lemma interval_near {A : Set ℝ} (ha : A ⊆ Ioi 0) (hc : IsPathConnected A)
    (h : (0:ℝ) ∈ closure A) : ∃ b > (0:ℝ), Ioc 0 b ⊆ A := by
  obtain ⟨b,hb⟩ := hc.nonempty
  refine ⟨b,ha hb,?_⟩
  intro t ht
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_nhds.mp h (Iio t) (gt_mem_nhds ht.1)
  exact hc.isConnected.isPreconnected.Icc_subset hs' hb ⟨le_of_lt hs,ht.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma select_near {S : Set (ℝ × E)} (hs : Semi (fun z => z ∈ S))
    (he : Prod.fst '' S = Ioi 0) :
    ∃ b > (0:ℝ), ∃ g : ℝ → E, ContinuousOn g (Ioc 0 b) ∧ ∀ t ∈ Ioc 0 b, (t,g t) ∈ S := by
  have h0 : (0:ℝ) ∈ closure (Prod.fst '' S) := by
    rw [he,closure_Ioi]; exact le_rfl
  obtain ⟨A,ha,⟨hA,g,hc,hg⟩,hA'⟩ := (vector_sections hs).near h0
  obtain ⟨U,hu,hp,hh⟩ := (path_cover hA).near hA'
  rw [he] at ha
  obtain ⟨b,hb,hb'⟩ := interval_near (hu.trans ha) hp.2 hh
  exact ⟨b,hb,g,hc.mono (hb'.trans hu),fun t ht => hg t (hu (hb' ht))⟩

variable {S : Set E} {x : E}

lemma nearby_family (h : Semi (fun y => y ∈ S)) (hx : x ∈ closure S) :
    ∃ b > (0:ℝ), ∃ g : ℝ → E, ContinuousOn g (Ioc 0 b) ∧
      ∀ t ∈ Ioc 0 b, g t ∈ S ∧ gap (g t) x < t := by
  let R := {z : ℝ × E | z.2 ∈ S ∧ gap z.2 x < z.1}
  have hR : Semi (fun z => z ∈ R) :=
    (h.preimage PMap.snd).and (semi_gap PMap.snd (PMap.const x) PMap.fst.scalar)
  refine select_near hR ?_
  ext t
  constructor
  · rintro ⟨⟨a,y⟩,⟨_,hy⟩,rfl⟩
    exact (gap_nonneg y x).trans_lt hy
  intro ht
  obtain ⟨y,hy,h'⟩ := mem_closure_iff_nhds.mp hx _ (gap_nhds ht)
  exact ⟨(t,y),⟨h',hy⟩,rfl⟩

end

end StructureCompetition.SemiGeometry
