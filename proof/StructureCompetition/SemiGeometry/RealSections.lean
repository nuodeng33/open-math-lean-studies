module

public import StructureCompetition.SemiGeometry.Sections

/-! Continuous selections on intervals, and on arbitrary semialgebraic real fibers. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {S : Set (E × ℝ)}

omit [FiniteDimensional ℝ E] in
lemma sections_of_subfamily {T : Set (E × ℝ)} (ht : Sections T) (hs : T ⊆ S)
    (he : Prod.fst '' T = Prod.fst '' S) : Sections S := by
  rw [Sections,← he]
  exact ht.refine fun _ _ h => .single (h.mono hs)

lemma interval_sections (hs : Strip S) (hb : ∀ x, BddBelow (Above S x)) :
    Sections S := by
  let T := {z ∈ S | MidChoice (Above S z.1) z.2}
  have h : Semi (fun z => z ∈ T) := hs.1.and (semi_mid hs.1)
  have hT : Sections T := graph_sections h (fun _ _ a _ b => mid_unique a.2 b.2)
  have ht : T ⊆ S := fun _ h => h.1
  refine sections_of_subfamily hT ht (Set.Subset.antisymm (image_mono ht) ?_)
  rintro _ ⟨⟨x,t⟩,hx,rfl⟩
  obtain ⟨y,hy,hm⟩ := mid_exists (show (Above S x).Nonempty from ⟨t,hx⟩) (hb x) (hs.2.2 x)
  exact ⟨(x,y),⟨hy,hm⟩,rfl⟩

lemma nonnegative_sections (h : Semi (fun z => z ∈ S))
    (hn : ∀ z ∈ S, 0 ≤ z.2) : Sections S := by
  have hh : Covered (fun U => Strip U ∧ U ⊆ S) S :=
    (strips h).refine (fun _ hU hV => .single ⟨hV,hU⟩)
  apply Sections.of_cover hh
  rintro U ⟨hu,hsub⟩
  exact interval_sections hu (fun _ => ⟨0,fun _ hx => hn _ (hsub hx)⟩)

theorem scalar_sections (h : Semi (fun z => z ∈ S)) : Sections S := by
  let U := {z : E × ℝ | z ∈ S ∧ 0 ≤ z.2}
  let V := {z : E × ℝ | (z.1,-z.2) ∈ S ∧ 0 ≤ z.2}
  have hn : Semi (fun z : E × ℝ => 0 ≤ z.2) := (IsPoly.const _).le PMap.snd.scalar
  have hu : Sections U := nonnegative_sections (h.and hn) (fun _ hz => hz.2)
  have hf : PMap (fun z : E × ℝ => (z.1,-z.2)) :=
    PMap.fst.prod (PMap.linear (-(LinearMap.snd ℝ E ℝ)))
  have hv : Sections V := nonnegative_sections ((h.preimage hf).and hn) (fun _ hz => hz.2)
  rw [Sections]
  have he : Prod.fst '' S = Prod.fst '' U ∪ Prod.fst '' V := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,hz,rfl⟩
      rcases le_total 0 b with hb|hb
      · exact Or.inl ⟨(a,b),⟨hz,hb⟩,rfl⟩
      exact Or.inr ⟨(a,-b),⟨by simpa using hz,neg_nonneg.mpr hb⟩,rfl⟩
    rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨z,hz.1,rfl⟩
    exact ⟨(z.1,-z.2),hz.1,rfl⟩
  rw [he]
  refine .union (hu.refine fun _ _ h' => .single (h'.mono (fun _ hz => hz.1))) ?_
  apply hv.refine
  rintro A _ ⟨ha,g,hc,hg⟩
  exact .single ⟨ha,fun x => -g x,hc.neg,fun _ hx => (hg _ hx).1⟩

end

end StructureCompetition.SemiGeometry
