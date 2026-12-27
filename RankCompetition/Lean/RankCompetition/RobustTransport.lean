module

public import StructureCompetition.SemiGeometry.Presentations
public import Mathlib.Tactic

/-!
Local openness transfers through a presentation at every point where
both stages are open relative to their own output closures. This also
gives density separately inside any chosen open region downstairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry Set Filter Topology

namespace RankCompetition.Transport

variable {P Q X Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : P → Y} {e : P → X} {q : Q → P}

theorem passes (he : Continuous e) (hi : Function.Injective e)
    (hq : Continuous q) (hs : Function.Surjective q) :
    robustLocus (e ∘ q) ∩ q ⁻¹' robustLocus f ⊆ robustLocus (f ∘ q) := by
  have ho := (isOpen_robustLocus (e ∘ q)).inter ((isOpen_robustLocus f).preimage hq)
  refine interior_maximal ?_ ho
  rintro z ⟨hz,hf⟩ U hu
  have h₁ := robustLocus_subset_openLocus (e ∘ q) hz U hu
  have h₂ : q '' U ∈ 𝓝 (q z) := by
    have h₃ : Tendsto e (𝓝 (q z)) (𝓝[closure (range (e ∘ q))] (e (q z))) :=
      tendsto_nhdsWithin_iff.mpr ⟨he.continuousAt,
        (Eventually.of_forall (fun x => subset_closure (by
          obtain ⟨a,rfl⟩ := hs x
          exact mem_range_self a)))⟩
    refine mem_of_superset (h₃ h₁) ?_
    rintro x ⟨y,hy,hy'⟩
    exact ⟨y,hy,hi hy'⟩
  rw [range_comp_of_surjective f hs,image_comp]
  exact robustLocus_subset_openLocus f hf _ h₂

theorem pulls_dense (he : IsEmbedding e) (hs : Function.Surjective q)
    (hd : closure ((e ∘ q) '' robustLocus (e ∘ q)) = closure (range (e ∘ q))) :
    Dense (q '' robustLocus (e ∘ q)) := by
  intro x
  rw [he.closure_eq_preimage_closure_image,← image_comp,hd,range_comp_of_surjective e hs]
  exact subset_closure (mem_range_self x)

theorem region_dense {A R : Set P} (hd : Dense A) (ho : IsOpen R) :
    R ⊆ closure (A ∩ R) := by
  intro x hx
  rw [mem_closure_iff]
  intro U hu h
  obtain ⟨y,⟨hy,hr⟩,ha⟩ := mem_closure_iff.mp (hd x) (U ∩ R) (hu.inter ho) ⟨h,hx⟩
  exact ⟨y,hy,ha,hr⟩

end RankCompetition.Transport
