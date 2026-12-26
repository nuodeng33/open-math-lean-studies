module

public import Fourteen.Solution

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes
namespace Fourteen

/-- A subfield realization is allowed to relabel every face. -/
def DefinedOver (V : Finset Point) (K : Subfield ℝ) : Prop :=
  ∃ W : Finset Point, IsVertexSet W ∧ (∀ w ∈ W, ∀ k, w k ∈ K) ∧
    Nonempty (Faces V ≃o Faces W)

theorem necessary_field {p : Fin 14 → Point} {L : Fin 20 → Form}
    (h : Pattern (hom ∘ p) L) {K : Subfield ℝ}
    (hd : DefinedOver (Transfer.vertices p) K) : Real.sqrt 5 ∈ K := by
  obtain ⟨W, _, hw, ⟨e⟩⟩ := hd
  obtain ⟨w, M, hW, hwM⟩ := Transfer.pattern_transfer h e
  have hcoord : ∀ i k, (hom ∘ w) i k ∈ K := by
    intro i k
    refine Fin.cases ?_ (fun a ↦ hw (w i) (hW i) a) k
    exact K.one_mem
  have hx : ratio (hom ∘ w) M ∈ K := ratio_mem K _ _ hwM hcoord
  rw [← forced_value hwM]
  exact K.add_mem (K.mul_mem (Construction.two_mem K) hx) K.one_mem

/-- The exact field of realization of one fixed fourteen-vertex
combinatorial type, simultaneously for every subfield of the reals. -/
theorem exact_field :
    ∃ V : Finset Point, IsVertexSet V ∧ V.card = 14 ∧
      ∀ K : Subfield ℝ, DefinedOver V K ↔ Real.sqrt 5 ∈ K := by
  obtain ⟨p, L, h, hc⟩ := field_model
  obtain ⟨hv, hn⟩ := Transfer.vertex_set h
  refine ⟨Transfer.vertices p, hv, hn, fun K ↦ ⟨necessary_field h, ?_⟩⟩
  intro hK
  refine ⟨_, hv, ?_, ⟨OrderIso.refl _⟩⟩
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  exact hc K hK i

end Fourteen
