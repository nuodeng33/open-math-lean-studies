module

public import StructureCompetition.SemiGeometry.Presentations

/-! The same connected-fiber presentation is semialgebraic and has a continuous section. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable {Q : Type*} [TopologicalSpace Q] {q : Q → P}

variable (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))

include he h

theorem universal_presents : Presents e (universalProj f) := by
  let a : universalSpace f → E × ℝ := fun z => (e z.val.1,z.val.2)
  have ha : IsEmbedding a :=
    (he.prodMap (IsEmbedding.id (X := ℝ))).comp IsEmbedding.subtypeVal
  refine presents_of_graph (continuous_universalProj f) (surjective_universalProj f) ha ?_
  let W := E × E × ℝ
  have h₁ : PMap (fun z : W => z.1) := PMap.fst
  have h₂ : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have ht : IsPoly (fun z : W => z.2.2) := (PMap.snd.comp PMap.snd).scalar
  have hb := ((semi_parameter h).preimage h₁).and ht.zero
  have hh := ((stable_semi he h).preimage h₁).and (ht.positive.and (ht.le (IsPoly.const 1)))
  refine ((semi_eq h₁ h₂).and (hb.or hh)).congr ?_
  rintro ⟨x,y,t⟩
  change x = y ∧ ((x ∈ Set.range e ∧ t = 0) ∨ (x ∈ e '' stableCore f ∧ 0 < t ∧ t ≤ 1)) ↔ _
  constructor
  · rintro ⟨rfl,(⟨⟨p,rfl⟩,rfl⟩|⟨⟨p,hp,rfl⟩,ht⟩)⟩
    · exact ⟨universalSection f p,rfl⟩
    exact ⟨⟨(p,t),Or.inr ⟨hp,ht⟩⟩,rfl⟩
  rintro ⟨⟨⟨p,u⟩,hp⟩,hz⟩
  change (e p,e p,u) = (x,y,t) at hz
  cases hz
  refine ⟨rfl,?_⟩
  rcases hp with hp|hp
  · exact Or.inl ⟨⟨p,rfl⟩,hp.2⟩
  exact Or.inr ⟨⟨p,hp.1,rfl⟩,hp.2⟩

theorem presentation_adaptive (hf : Continuous f) (hq : Presents e q) (K : Set F) :
    W_inf_R (f ∘ q) K = W_inf_target f K ∧ W_inf_M (f ∘ q) K = W_inf_target f K := by
  obtain ⟨hc,hs,n,a,ha,hh⟩ := hq
  have ht := adaptive ha (hf.comp hc) (diagram_comp he.injective h hh) K
  rwa [W_inf_target_comp f hs] at ht

theorem presentation_lower [Nonempty P] (hf : Continuous f) (hq : Presents e q)
    {K : Set F} (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_M f K j ≤ W_R (f ∘ q) K j ∧ W_M f K j ≤ W_M (f ∘ q) K j := by
  obtain ⟨hc,hs,n,a,ha,hh⟩ := hq
  have hg := diagram_comp he.injective h hh
  have : Nonempty Q := by
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    exact ⟨(hs p).choose⟩
  let _ := stable_nonempty he hf h
  let _ := robust_nonempty ha (hf.comp hc) hg
  let _ := stable_nonempty ha (hf.comp hc) hg
  exact ⟨W_M_le_W_R_comp f hc hs hk hn hj,W_M_le_W_M_comp f hc hs hk hn hj⟩

end

end StructureCompetition.SemiGeometry
