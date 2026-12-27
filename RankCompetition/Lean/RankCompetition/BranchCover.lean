module

public import RankCompetition.RobustTransport
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
Refining one chosen robust region through a continuous presentation. We keep the intersection with that particular region when taking each output closure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry Set Filter Topology MeasureTheory
open scoped ENNReal

namespace RankCompetition.Transport

variable {P Q X Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : P → Y} {e : P → X} {q : Q → P} {R : Set P}

def portion (f : P → Y) (q : Q → P) (R : Set P)
    (u : ConnectedComponents (robustLocus (f ∘ q))) : Set Y :=
  closure ((f ∘ q) '' (componentSet (f ∘ q) u ∩ q ⁻¹' R))

theorem cover [Finite (ConnectedComponents (robustLocus (f ∘ q)))]
    (he : IsEmbedding e) (hf : Continuous f) (hq : Continuous q) (hs : Function.Surjective q)
    (hd : Dense (q '' robustLocus (e ∘ q))) (ho : IsOpen R) (hr : R ⊆ robustLocus f) :
    closure (f '' R) ⊆ ⋃ u, portion f q R u := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have ht : f '' R ⊆ closure (f '' ((q '' robustLocus (e ∘ q)) ∩ R)) :=
    (image_mono (region_dense hd ho)).trans (image_closure_subset_closure_image hf)
  refine ht.trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure))
  rintro y ⟨x,⟨⟨z,hz,rfl⟩,hR⟩,rfl⟩
  have hp : z ∈ robustLocus (f ∘ q) :=
    passes he.continuous he.injective hq hs ⟨hz,hr hR⟩
  exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨z,hp⟩,
    subset_closure ⟨z,⟨⟨hp,rfl⟩,hR⟩,rfl⟩⟩

theorem trapped (hq : Continuous q) (hs : Function.Surjective q)
    {c : ConnectedComponents (stableCore f)} (hc : R ⊆ stableComponentSet f c)
    {u : ConnectedComponents (robustLocus (f ∘ q))}
    (hu : (portion f q R u).Nonempty) :
    q '' componentSet (f ∘ q) u ⊆ stableComponentSet f c := by
  obtain ⟨d,hd,_⟩ := robustComponent_maps_into_stableCore f hq hs u
  obtain ⟨z,hz,hr⟩ := Set.image_nonempty.mp (Set.Nonempty.of_closure hu)
  have hj : d = c := by
    by_contra hn
    exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hn)
      (hd ⟨z,hz,rfl⟩) (hc hr)
  exact hj ▸ hd

variable [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ≥0∞}

omit [TopologicalSpace P] in
theorem some_portion [Finite (ConnectedComponents (robustLocus (f ∘ q)))]
    (h : closure (f '' R) ⊆ ⋃ u, portion f q R u)
    (ht : (∫⁻ y in closure (f '' R), w y ∂μ) = ⊤) :
    ∃ u, (portion f q R u).Nonempty ∧ (∫⁻ y in portion f q R u, w y ∂μ) = ⊤ := by
  let _ := Fintype.ofFinite (ConnectedComponents (robustLocus (f ∘ q)))
  have hu := lintegral_iUnion_le (μ:=μ) (portion f q R) w
  rw [tsum_fintype] at hu
  have hv := ht.ge.trans ((lintegral_mono_set h).trans hu)
  by_contra hn
  refine (ENNReal.sum_ne_top.mpr ?_) (top_unique hv)
  intro u _ he
  refine hn ⟨u,?_,he⟩
  by_contra ha
  rw [not_nonempty_iff_eq_empty.mp ha] at he
  simp at he

end RankCompetition.Transport
