module

public import TR03.GaussDet
public import TR03.GaussSplit

/-! Full column rank of a rectangular Gaussian matrix. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

theorem rows (e : α ↪ ι) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => G.submatrix e id) (law ι κ) (law α κ) := by
  classical
  let h : α ≃ ↥(Finset.univ : Finset α) :=
    ⟨fun i => ⟨i,Finset.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let f := h.trans (Finset.equivMap e Finset.univ)
  exact (reindex f (Equiv.refl κ)).comp
    (measurePreserving_fst.comp (splitRows (Finset.univ.map e)))

theorem injective_ae (h : Fintype.card κ ≤ Fintype.card ι) :
    ∀ᵐ G ∂law ι κ, Function.Injective G.mulVec := by
  classical
  let e : κ ↪ ι := Function.Embedding.nonempty_of_card_le h |>.some
  have hs : ∀ᵐ G ∂law ι κ, (G.submatrix e id).det ≠ 0 := by
    have he := det_ne_ae (ι := κ)
    rw [← (rows (κ := κ) e).map_eq] at he
    exact ae_of_ae_map (rows e).measurable.aemeasurable he
  filter_upwards [hs] with G hg
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hg
  exact congrArg (fun z => z ∘ e) hxy

end TR03.Gauss
