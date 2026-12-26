module

public import Fourteen.TransferDimension
public import Fourteen.TransferExposure
public import Fourteen.TransferOrder

/-!
# Vertex sets and incidence transfer for arbitrary certified tables

Every realization gives a full-dimensional four-polytope with exactly the prescribed
number of vertices. The selected rows and columns then transfer to any isomorphic
poset of nonempty exposed faces. The rows need not list all facets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen.Transfer

variable {n : ℕ}

def vertices (p : Fin n → Point) : Finset Point := Finset.univ.image p

@[simp] lemma coe_vertices (p : Fin n → Point) :
    (vertices p : Set Point) = Set.range p := by simp [vertices]

namespace Certificate

variable {F : Type} [Fintype F] (C : Certificate n F)
  {p : Fin n → Point} {L : F → Form}

theorem vertex_set (h : C.Realizes p L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = n := by
  constructor
  · unfold IsVertexSet
    rw [coe_vertices]
    exact ⟨C.full_dimensional h, C.extreme_points h⟩
  · exact (Finset.card_image_of_injective _ (C.points_injective h)).trans (by simp)

private lemma singletons (h : C.Realizes p L) (i : Fin n) :
    ∃ A : Faces (vertices p), A.val = {p i} := by
  refine ⟨⟨{p i}, ?_, Set.singleton_nonempty _⟩, rfl⟩
  rw [coe_vertices]
  exact C.singleton_face h i

omit [Fintype F] in
private lemma supports (h : C.Realizes p L) (f : F) :
    ∃ B : Faces (vertices p), ∀ i, p i ∈ B.val ↔ C.incident f i = true := by
  let S := {x ∈ convexHull ℝ (Set.range p) | L f (hom x) = 0}
  have he (i : Fin n) : p i ∈ S ↔ C.incident f i = true := by
    exact ⟨fun hi ↦ (C.slack_iff h f i).mp hi.2,
      fun hi ↦ ⟨subset_convexHull ℝ _ (Set.mem_range_self i), C.slack_zero h hi⟩⟩
  obtain ⟨i, hi⟩ := C.touches f
  refine ⟨⟨S, ?_, ⟨p i, (he i).mpr hi⟩⟩, he⟩
  rw [coe_vertices]
  apply exposed_cut
  rintro _ ⟨j, rfl⟩
  exact C.slack_nonneg h f j

/-- The target generators may contain redundant points. Only one target generator
from each image of an exposed singleton is needed. -/
theorem pattern_transfer (h : C.Realizes p L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin n → Point) (M : F → Form), (∀ i, w i ∈ W) ∧ C.Realizes w M := by
  choose A hA using C.singletons h
  choose B hB using C.supports h
  choose w hW hwA using fun i ↦ contains_generator (e (A i))
  choose M hM using fun f ↦ face_form (e (B f))
  refine ⟨w, M, hW, fun f i ↦ ?_⟩
  have hinc : w i ∈ (e (B f)).val ↔ C.incident f i = true :=
    (incidence_iff e (A i) (B f) (hA i) (hwA i)).trans (hB f i)
  split
  · next hi => exact (hM f (w i) (hW i)).1 (hinc.mpr hi)
  · next hi => exact (hM f (w i) (hW i)).2 (mt hinc.mp hi)

end Certificate
end Fourteen.Transfer
