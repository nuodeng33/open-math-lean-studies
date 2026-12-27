module

public import TR03.GaussLaw

/-! Elementary measurable row and column partitions of Gaussian matrices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]


theorem splitSum :
    MeasurePreserving (fun G : Matrix (α ⊕ β) κ ℝ =>
        (G.submatrix Sum.inl id, G.submatrix Sum.inr id))
      (law (α ⊕ β) κ) ((law α κ).prod (law β κ)) := by
  apply of_pack ((continuous_id.matrix_submatrix _ _).measurable.prodMk
    (continuous_id.matrix_submatrix _ _).measurable)
  have h := measurePreserving_sumPiEquivProdPi
    (fun _ : (α × κ) ⊕ (β × κ) => gaussianReal 0 1)
  exact (pack_preserving.prod pack_preserving).comp
    (h.comp (iid_equiv (Equiv.sumProdDistrib α β κ).symm))

theorem splitSumCols :
    MeasurePreserving (fun G : Matrix ι (α ⊕ β) ℝ =>
        (G.submatrix id Sum.inl, G.submatrix id Sum.inr))
      (law ι (α ⊕ β)) ((law ι α).prod (law ι β)) :=
  (transpose.prod transpose).comp (splitSum.comp transpose)

theorem reindex (e : α ≃ ι) (f : β ≃ κ) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => G.submatrix e f) (law ι κ) (law α β) := by
  apply of_pack (continuous_id.matrix_submatrix _ _).measurable
  exact pack_preserving.comp (iid_equiv (e.prodCongr f))

theorem splitRows [DecidableEq ι] (S : Finset ι) :
    MeasurePreserving (fun G : Matrix ι κ ℝ =>
        (G.submatrix (Subtype.val : S → ι) id, G.submatrix (Subtype.val : ↥(Sᶜ) → ι) id))
      (law ι κ) ((law S κ).prod (law ↥(Sᶜ) κ)) := by
  let e : ↥S ⊕ ↥(Sᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => Finset.mem_compl)).trans
      (Equiv.sumCompl (fun i => i ∈ S))
  exact splitSum.comp (reindex e (Equiv.refl κ))

end TR03.Gauss
