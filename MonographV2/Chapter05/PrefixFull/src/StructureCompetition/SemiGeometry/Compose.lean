module

public import StructureCompetition.SemiGeometry.RealSections

/-! Changing the fiber coordinates and composing selections. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Module
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

variable {S : Set (E × F)}

def pull (e : G ≃ₗ[ℝ] F) (S : Set (E × F)) := {z : E × G | (z.1,e z.2) ∈ S}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma semi_pull (e : G ≃ₗ[ℝ] F) (h : Semi (fun z => z ∈ S)) :
    Semi (fun z => z ∈ pull e S) :=
  h.preimage (PMap.fst.prod ((PMap.linear e.toLinearMap).comp PMap.snd))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma proj_pull (e : G ≃ₗ[ℝ] F) :
    Prod.fst '' pull e S = Prod.fst '' S := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨(a,e b),h,rfl⟩
  rintro ⟨⟨a,b⟩,h,rfl⟩
  exact ⟨(a,e.symm b),by change (a,e (e.symm b)) ∈ S; rwa [e.apply_symm_apply],rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem sections_transfer (e : G ≃ₗ[ℝ] F) (h : Sections (pull e S)) : Sections S := by
  rw [Sections,← proj_pull e]
  apply h.refine
  rintro A _ ⟨ha,g,hg,hg'⟩
  exact .single ⟨ha,e ∘ g,e.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hg,hg'⟩

def reassociate (R : Set (E × (F × ℝ))) : Set ((E × F) × ℝ) :=
  {z | (z.1.1,z.1.2,z.2) ∈ R}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma semi_reassociate {R : Set (E × (F × ℝ))} (h : Semi (fun z => z ∈ R)) :
    Semi (fun z => z ∈ reassociate R) :=
  h.preimage ((PMap.fst.comp PMap.fst).prod ((PMap.snd.comp PMap.fst).prod PMap.snd))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [NormedSpace ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ F] [NormedAddCommGroup F] in
lemma proj_reassociate (R : Set (E × (F × ℝ))) :
    Prod.fst '' (Prod.fst '' reassociate R) = Prod.fst '' R := by
  rw [image_image]
  ext x
  constructor
  · rintro ⟨⟨⟨u,v⟩,t⟩,h,rfl⟩
    exact ⟨(u,v,t),h,rfl⟩
  rintro ⟨⟨u,v,t⟩,h,rfl⟩
  exact ⟨((u,v),t),h,rfl⟩

theorem sections_step {R : Set (E × (F × ℝ))} (h : Semi (fun z => z ∈ R))
    (ih : ∀ A : Set (E × F), Semi (fun z => z ∈ A) → Sections A) : Sections R := by
  rw [Sections,← proj_reassociate]
  have hc := scalar_sections (semi_reassociate h)
  refine hc.map (fun U => Prod.fst '' U) (image_empty _) (image_union _) ?_
  rintro A ⟨ha,g,hg,hg'⟩
  apply (ih _ ha).refine
  rintro B _ ⟨hb,f,hf,hf'⟩
  have hh := continuousOn_id.prodMk hf
  exact .single ⟨hb,fun x => (f x,g (x,f x)),hf.prodMk (hg.comp hh (fun _ hx => hf' _ hx)),
    fun _ hx => hg' _ (hf' _ hx)⟩

end

end StructureCompetition.SemiGeometry
