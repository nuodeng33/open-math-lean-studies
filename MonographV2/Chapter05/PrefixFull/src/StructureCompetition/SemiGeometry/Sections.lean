module

public import StructureCompetition.SemiGeometry.Midpoints

/-! Continuous sections on a finite semialgebraic cover of a projection. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def Selects (S : Set (E × F)) (U : Set E) :=
  Semi (fun x => x ∈ U) ∧ ∃ g : E → F, ContinuousOn g U ∧ ∀ x ∈ U, (x,g x) ∈ S

def Sections (S : Set (E × F)) := Covered (Selects S) (Prod.fst '' S)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
lemma Selects.mono {S T : Set (E × F)} {U : Set E} (h : Selects S U) (ht : S ⊆ T) :
    Selects T U := by
  obtain ⟨hs,g,hg,hg'⟩ := h
  exact ⟨hs,g,hg,fun x hx => ht (hg' x hx)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
theorem Sections.of_cover {S : Set (E × F)} {P : Set (E × F) → Prop} (h : Covered P S)
    (g : ∀ A, P A → Sections A) : Sections S := by
  induction h with
  | empty => rw [Sections,image_empty]; exact .empty
  | single hp => exact g _ hp
  | union _ _ i j =>
    rw [Sections,image_union]
    exact .union (i.refine fun _ _ h => .single (h.mono subset_union_left))
      (j.refine fun _ _ h => .single (h.mono subset_union_right))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ F] [NormedSpace ℝ E] in
lemma section_continuous {S : Set (E × F)} {g : E → F}
    (ho : OpenFibers S) (h : ∀ x, (Above S x).Subsingleton)
    (hg : ∀ x ∈ Prod.fst '' S, (x,g x) ∈ S) : ContinuousOn g (Prod.fst '' S) := by
  intro x hx V hv
  rw [mem_map,mem_nhdsWithin_iff_eventually]
  filter_upwards [ho _ _ (hg x hx) V hv] with y hy
  intro h'
  obtain ⟨a,ha,ha'⟩ := hy _ (hg y h')
  change g y ∈ V
  exact (show a = g y from h y ha' (hg y h')) ▸ ha

theorem graph_sections {S : Set (E × ℝ)} (hs : Semi (fun z => z ∈ S))
    (h : ∀ x, (Above S x).Subsingleton) : Sections S := by
  have hh : Covered (fun U => Strip U ∧ U ⊆ S) S :=
    (strips hs).refine (fun _ hU hV => .single ⟨hV,hU⟩)
  refine hh.map (fun U => Prod.fst '' U) (image_empty _) (image_union _) ?_
  rintro U ⟨⟨hU,ho,_⟩,hu⟩
  have hx : ∀ x ∈ Prod.fst '' U, ∃ y, (x,y) ∈ U := by
    rintro _ ⟨⟨x,y⟩,hy,rfl⟩
    exact ⟨y,hy⟩
  choose! g hg using hx
  have hs' (x) : (Above U x).Subsingleton := fun _ hv _ hw => h x (hu hv) (hu hw)
  exact .single ⟨hU.project_fst,g,section_continuous ho hs' hg,fun x h' => hu (hg x h')⟩

end

end StructureCompetition.SemiGeometry
