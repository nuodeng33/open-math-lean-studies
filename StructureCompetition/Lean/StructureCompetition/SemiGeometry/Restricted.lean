module

public import StructureCompetition.SemiGeometry.Drop
public import StructureCompetition.StableCore.Glaeser

/-! The restricted graph and its neighborhood tests with a fixed target. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable {T : Set P}

def restricted {P E F : Type*} (e : P → E) (f : P → F) (T : Set P) : Set (F × E) :=
  (fun p => (f p,e p)) '' T

omit [TopologicalSpace P] [NormedSpace ℝ E] [NormedAddCommGroup E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ F] [NormedAddCommGroup F] [FiniteDimensional ℝ F] in
lemma restricted_image (e : P → E) (f : P → F) (T : Set P) :
    Prod.fst '' restricted e f T = f '' T := by
  rw [restricted,image_image]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma semi_restricted (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))
    (ht : Semi (fun z => z ∈ e '' T)) : Semi (fun z => z ∈ restricted e f T) := by
  refine (h.and (ht.preimage PMap.snd)).congr ?_
  intro z
  constructor
  · rintro ⟨⟨p,rfl⟩,⟨q,hq,heq⟩⟩
    exact ⟨p,he.injective (show e q = e p from heq) ▸ hq,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨⟨p,rfl⟩,p,hp,rfl⟩

def Along {F E : Type*} [TopologicalSpace F] [TopologicalSpace E]
    (S : Set (F × E)) (L : Set F) (z : F × E) :=
  ∀ V ∈ 𝓝 z.2, {y | ∃ b ∈ V, (y,b) ∈ S} ∈ 𝓝[L] z.1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma along_iff (he : IsEmbedding e) {L : Set F} :
    Along (restricted e f T) L (f p,e p) ↔
    ∀ U ∈ 𝓝 p, f '' (U ∩ T) ∈ 𝓝[L] f p := by
  constructor
  · intro h U hu
    rw [he.toIsInducing.nhds_eq_comap,mem_comap] at hu
    obtain ⟨V,hv,hh⟩ := hu
    apply Filter.mem_of_superset (h V hv)
    rintro y ⟨b,hb,q,hq,heq⟩
    obtain ⟨rfl,rfl⟩ := (show f q = y ∧ e q = b from Prod.mk.inj heq)
    exact ⟨q,⟨hh hb,hq⟩,rfl⟩
  intro h V hv
  apply Filter.mem_of_superset (h (e ⁻¹' V) (he.continuous.continuousAt.preimage_mem_nhds hv))
  rintro _ ⟨q,⟨hq,hq'⟩,rfl⟩
  exact ⟨e q,hq,q,hq',rfl⟩

theorem semi_along {S : Set (F × E)} {L : Set F} (h : Semi (fun z => z ∈ S))
    (hl : Semi (fun x => x ∈ L)) : Semi (Along S L) := by
  have hn := semi_within (A := outputs S) (x := fun u => u.1.1) hl
    (PMap.fst.comp PMap.fst) (semi_outputs h)
  refine (PMap.snd.scalar.positive.imp hn).forall_real.congr ?_
  intro z
  change (∀ r : ℝ, 0 < r → outputs S (z,r) ∈ 𝓝[L] z.1) ↔ _
  refine ⟨?_,fun h _ hr => h _ (gap_nhds hr)⟩
  intro hf V hv
  obtain ⟨r,hr,hh⟩ := gap_small hv
  refine Filter.mem_of_superset (hf r hr) ?_
  rintro y ⟨b,hb,h'⟩
  exact ⟨b,hh b hb,h'⟩

end

end StructureCompetition.SemiGeometry
