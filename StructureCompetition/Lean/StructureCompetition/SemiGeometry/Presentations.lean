module

public import StructureCompetition.SemiGeometry.StableSets

/-! Semialgebraic presentations by embeddings and their output graphs. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable {Q : Type*} [TopologicalSpace Q] {q : Q → P}

def Presents {P Q E : Type*} [TopologicalSpace Q] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : P → E) (q : Q → P) :=
  Continuous q ∧ Function.Surjective q ∧ ∃ (n : ℕ) (a : Q → Model n),
    IsEmbedding a ∧ Semi (fun z => z ∈ Diagram a (e ∘ q))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
theorem presents_of_graph (hq : Continuous q) (hs : Function.Surjective q)
    {a : Q → G} (ha : IsEmbedding a) (hh : Semi (fun z => z ∈ Diagram a (e ∘ q))) :
    Presents e q := by
  let c := coords G
  refine ⟨hq,hs,_,c ∘ a,c.toHomeomorph.isEmbedding.comp ha,?_⟩
  have hm : PMap (fun z : E × Model (Module.finrank ℝ G) => (z.1,c.symm z.2)) :=
    PMap.fst.prod ((PMap.linear c.symm.toLinearMap).comp PMap.snd)
  refine (hh.preimage hm).congr ?_
  rintro ⟨y,w⟩
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨h₁,h₂⟩ := (show e (q u) = y ∧ a u = c.symm w from Prod.mk.inj hu)
    exact ⟨u,Prod.ext h₁ (show c (a u) = w by rw [h₂,c.apply_symm_apply])⟩
  rintro ⟨u,hu⟩
  obtain ⟨h₁,h₂⟩ := (show e (q u) = y ∧ c (a u) = w from Prod.mk.inj hu)
  exact ⟨u,Prod.ext h₁ (show a u = c.symm w by rw [← h₂,c.symm_apply_apply])⟩

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ F] [TopologicalSpace P]
    [TopologicalSpace Q] in
theorem diagram_comp (he : Function.Injective e)
    (hf : Semi (fun z => z ∈ Diagram e f))
    {a : Q → G} (hq : Semi (fun z => z ∈ Diagram a (e ∘ q))) :
    Semi (fun z => z ∈ Diagram a (f ∘ q)) := by
  let V := (F × G) × E
  have hx : PMap (fun z : V => z.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun z : V => z.1.2) := PMap.snd.comp PMap.fst
  have hh := (hf.preimage (hx.prod PMap.snd)).and (hq.preimage (PMap.snd.prod hy))
  refine hh.exists_vector.congr ?_
  rintro ⟨y,w⟩
  constructor
  · rintro ⟨x,⟨p,hp⟩,⟨u,hu⟩⟩
    have h₁ : f p = y ∧ e p = x := Prod.mk.inj hp
    have h₂ : e (q u) = x ∧ a u = w := Prod.mk.inj hu
    have heq := he (h₂.1.trans h₁.2.symm)
    exact ⟨u,Prod.ext (show f (q u) = y by rw [heq,h₁.1]) h₂.2⟩
  rintro ⟨u,hu⟩
  have h₁ : f (q u) = y ∧ a u = w := Prod.mk.inj hu
  exact ⟨e (q u),⟨q u,Prod.ext h₁.1 rfl⟩,u,Prod.ext rfl h₁.2⟩

end

end StructureCompetition.SemiGeometry
