module

public import Fourteen.TransferShared

/-!
# Transferring the fourteen-point obstruction

Apply the shared geometric transfer to the fourteen-column certificate. Rationality
is required only of the target generators, not the exposing forms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen

namespace Transfer

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

theorem vertex_set (h : Pattern (hom ∘ p) L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 14 :=
  table.vertex_set h

theorem pattern_transfer (h : Pattern (hom ∘ p) L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin 14 → Point) (M : Fin 20 → Form), (∀ i, w i ∈ W) ∧ Pattern (hom ∘ w) M :=
  table.pattern_transfer h e

/-- An isomorphic nonempty face poset on rational generators produces exactly the
same homogeneous zero/positive incidence pattern. -/
theorem rational_transfer (h : Pattern (hom ∘ p) L) {W : Finset Point}
    (hw : ∀ w ∈ W, ∀ k, ∃ q : ℚ, (q : ℝ) = w k)
    (e : Faces (vertices p) ≃o Faces W) : RationalModel := by
  obtain ⟨w, M, hW, hwM⟩ := pattern_transfer h e
  refine ⟨hom ∘ w, M, hwM, ?_⟩
  · intro i k
    refine Fin.cases ⟨1, ?_⟩ (fun a ↦ hw (w i) (hW i) a) k
    simp [hom]

end Transfer

/-- The geometric and arithmetic certificates imply the desired vertex count. -/
theorem transfer_pattern {p : Fin 14 → Point} {L : Fin 20 → Form}
    (h : Pattern (fun i ↦ hom (p i)) L) (hn : ¬ RationalModel) : 14 ∈ vertexCounts := by
  obtain ⟨hv, hc⟩ := Transfer.vertex_set h
  refine ⟨Transfer.vertices p, hv, hc, ?_⟩
  rintro ⟨W, _, hw, ⟨e⟩⟩
  exact hn (Transfer.rational_transfer h hw e)

theorem transfer (hr : ∃ (p : Fin 14 → Point) (L : Fin 20 → Form),
    Pattern (fun i ↦ hom (p i)) L) (hn : ¬ RationalModel) : 14 ∈ vertexCounts := by
  obtain ⟨p, L, h⟩ := hr
  exact transfer_pattern h hn

end Fourteen
