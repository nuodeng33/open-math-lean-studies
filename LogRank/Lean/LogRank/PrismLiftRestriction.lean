module

public import LogRank.PrismLiftBase

/-! Compress both inputs and the output, preserving every test on the resulting coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Module

theorem range_factor {A : Matrix Z I ℝ} (h : Contractive A) :
    ∃ n ≤ Fintype.card I, ∃ D : Matrix (Fin n) I ℝ,
      Contractive D ∧ ∀ x, test D x = test A x := by
  obtain ⟨P⟩ := Angle.frameOfSpace (LinearMap.range A.mulVecLin)
  refine ⟨_,(Matrix.finrank_range_mulVecLin A).trans_le A.rank_le_card_width,
    P.Bᵀ * A,dim_compose (dim_frame_basis P).trans h,?_⟩
  intro x
  rw [test,← mulVec_mulVec]
  exact P.bill (show A *ᵥ x ∈ LinearMap.range A.mulVecLin from ⟨x,rfl⟩)

theorem compress (Q : Matrix Z (H × L) ℝ) (hQ : Contractive Q)
    (v : Y → H → ℝ) {W : Angle.Functions L} (P : Angle.Frame W) :
    ∃ n ≤ listRank v * finrank ℝ W,
      ∃ D : Matrix (Fin n) (Fin (listRank v) × Fin (finrank ℝ W)) ℝ,
      ∃ x : Y → Fin (listRank v) → ℝ, Contractive D ∧
        (∀ i, x i ⬝ᵥ x i = v i ⬝ᵥ v i) ∧
        ∀ i w, test D (tens (x i) w) = test Q (tens (v i) (P.B *ᵥ w)) := by
  unfold listRank
  obtain ⟨A⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range v))
  have hv (i : Y) : v i ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨n,hn,D,hD,h⟩ :=
    range_factor (dim_compose hQ (adv_contract_kron (dim_frame_basis A) (dim_frame_basis P)))
  refine ⟨n,?_,D,fun i => A.Bᵀ *ᵥ v i,hD,fun i => A.bill (hv i),?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using hn
  intro i w
  rw [h,test,← mulVec_mulVec,kron_tens,mulVec_mulVec]
  change test Q (tens (A.op *ᵥ v i) (P.B *ᵥ w)) = _
  rw [A.fix (hv i)]

end LogRank.PrismLift
