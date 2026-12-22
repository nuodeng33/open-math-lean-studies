module

public import StructureCompetition.SemiGeometry.Maximal

/-! Images, graphs and restrictions of real polynomial maps. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {S : Set E}

omit [FiniteDimensional ℝ E] in
lemma semi_eq {f g : E → F} (hf : PMap f) (hg : PMap g) :
    Semi (fun x => f x = g x) := by
  have hc := PMap.linear (coords F).toLinearMap
  have h : Semi (fun x => ∀ i, coords F (f x) i = coords F (g x) i) :=
    Semi.all_finite (p := fun i x => coords F (f x) i = coords F (g x) i)
      (fun i => ((PMap.proj i).comp (hc.comp hf)).scalar.eq ((PMap.proj i).comp (hc.comp hg)).scalar)
  exact h.congr (fun x => ⟨fun he => (coords F).injective (funext he),fun he _ => by rw [he]⟩)

omit [FiniteDimensional ℝ E] in
lemma semi_restricted_graph (hs : Semi (fun z => z ∈ S)) {f : E → F} (hf : PMap f) :
    Semi (fun z : F × E => z.2 ∈ S ∧ f z.2 = z.1) :=
  (hs.preimage PMap.snd).and (semi_eq (hf.comp PMap.snd) PMap.fst)

theorem semi_image (hs : Semi (fun z => z ∈ S)) {f : E → F} (hf : PMap f) :
    Semi (fun z => z ∈ f '' S) :=
  (semi_restricted_graph hs hf).exists_vector

omit [FiniteDimensional ℝ E] in
theorem polynomial_diagram (hs : Semi (fun z => z ∈ S)) {f : E → F} (hf : PMap f) :
    Semi (fun z => z ∈ Diagram (Subtype.val : S → E) (fun p => f p.val)) := by
  refine (semi_restricted_graph hs hf).congr ?_
  rintro ⟨a,b⟩
  change b ∈ S ∧ f b = a ↔ _
  constructor
  · rintro ⟨hb,rfl⟩
    exact ⟨⟨b,hb⟩,rfl⟩
  rintro ⟨⟨x,hx⟩,he⟩
  obtain ⟨rfl,rfl⟩ := (show f x = a ∧ x = b from Prod.mk.inj he)
  exact ⟨hx,rfl⟩

theorem pmap_continuous {f : E → F} (hf : PMap f) : Continuous f := by
  have hh : Continuous (fun x => coords F (f x)) :=
    continuous_pi fun i => poly_continuous ((PMap.proj i).comp
      ((PMap.linear (coords F).toLinearMap).comp hf)).scalar
  simpa [Function.comp_def] using (coords F).symm.continuous.comp hh

end

end StructureCompetition.SemiGeometry
