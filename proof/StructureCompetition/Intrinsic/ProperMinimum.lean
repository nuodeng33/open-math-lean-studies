module

public import StructureCompetition.Intrinsic.EveryPresentation

/-! A proper semialgebraic minimizer among all presentations, for all compact tests simultaneously. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}

def Minimizes (e : P → E) (f : P → Y) {Q : Type} [TopologicalSpace Q] (q : Q → P) :=
  ∀ K : Set Y, IsCompact K → K.Nonempty → ∀ j ≥ 1,
    IsLeast (robustCosts e f K j) (W_R (f ∘ q) K j) ∧
    IsLeast (stableCosts e f K j) (W_M (f ∘ q) K j) ∧
    (W_inf_target f K < W_M f K j ↔
      ∀ (D : Type) [TopologicalSpace D] (p : D → P), Presents e p →
        W_inf_R (f ∘ p) K < W_R (f ∘ p) K j)

theorem AttainsProper.minimum {c : HeightRule P ι} {k : ℕ}
    (h : AttainsProper e f c k) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    Minimizes e f (c.project k) := by
  intro K hk hn j hj
  have hr := (h.all_menus K).1 j
  have hm := (h.all_menus K).2.1 j
  have hp := h.model.presentation
  refine ⟨⟨⟨_,inferInstance,c.project k,hp,rfl⟩,?_⟩,
    ⟨⟨_,inferInstance,c.project k,hp,rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨D,d,p,hd,rfl⟩
    exact hr.trans_le (any_lower he hg hc hd hk hn hj).1
  · rintro _ ⟨D,d,p,hd,rfl⟩
    exact hm.trans_le (any_lower he hg hc hd hk hn hj).2
  · intro hs D _ p hd
    rw [(presentation_adaptive he hg hc hd K).1]
    exact hs.trans_le (any_lower he hg hc hd hk hn hj).1
  intro all
  have gap := all _ _ hp
  rwa [(presentation_adaptive he hg hc hp K).1,hr] at gap

theorem proper_simultaneous_minimum (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, AttainsProper e f c k ∧ Minimizes e f (c.project k) := by
  obtain ⟨j,_,c,N,hN,h⟩ := proper_minimum he hg hc
  exact ⟨j,inferInstance,c,N,hN,fun k hk =>
    ⟨h k hk,(h k hk).minimum he hg hc⟩⟩

end
end StructureCompetition.Intrinsic
