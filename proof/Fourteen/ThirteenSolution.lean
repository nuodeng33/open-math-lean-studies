module

public import Fourteen.Field
public import Fourteen.ThirteenObstruction
public import Fourteen.ThirteenTransfer
public import Fourteen.ThirteenReal

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes Fourteen
namespace Thirteen

theorem necessary_field {p : Fin 13 → Point} {L : Fin 21 → Form}
    (h : Pattern (hom ∘ p) L) {K : Subfield ℝ}
    (hd : DefinedOver (Transfer.vertices p) K) : Real.sqrt 5 ∈ K := by
  obtain ⟨W, _, hw, ⟨e⟩⟩ := hd
  obtain ⟨w, M, hW, hwM⟩ := Transfer.pattern_transfer h e
  apply field_of_points hwM K
  intro i k
  exact Fin.cases K.one_mem (fun a ↦ hw (w i) (hW i) a) k

theorem exact_field :
    ∃ V : Finset Point, IsVertexSet V ∧ V.card = 13 ∧
      ∀ K : Subfield ℝ, DefinedOver V K ↔ Real.sqrt 5 ∈ K := by
  obtain ⟨p, L, h, hc⟩ := field_model
  obtain ⟨hv, hn⟩ := Transfer.vertex_set h
  refine ⟨Transfer.vertices p, hv, hn, fun K ↦ ⟨necessary_field h, ?_⟩⟩
  intro hK
  refine ⟨_, hv, ?_, ⟨OrderIso.refl _⟩⟩
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  exact hc K hK i

theorem nonrational : 13 ∈ vertexCounts := by
  obtain ⟨p, L, h⟩ := real_model
  obtain ⟨hv, hn⟩ := Transfer.vertex_set h
  refine ⟨Transfer.vertices p, hv, hn, ?_⟩
  rintro ⟨W, _, hw, ⟨e⟩⟩
  obtain ⟨w, M, hW, hwM⟩ := Transfer.pattern_transfer h e
  apply no_rational hwM
  intro i k
  refine Fin.cases ⟨1, ?_⟩ (fun a ↦ hw (w i) (hW i) a) k
  simp [hom]

end Thirteen

namespace NonrationalFourPolytopes

theorem thirteen : 13 ∈ vertexCounts := Thirteen.nonrational

/-- Can the upper bound be reduced from $15$ to $14$ or fewer? -/
theorem firsching_four.variants.upper : ∃ n ≤ 14, n ∈ vertexCounts := by
  exact ⟨13, by decide, thirteen⟩

end NonrationalFourPolytopes
