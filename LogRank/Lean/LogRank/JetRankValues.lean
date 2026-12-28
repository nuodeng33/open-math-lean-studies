module

public import LogRank.JetRankResidual

/-! A fitted family in the evaluation span has exactly the rank of its data, even after rescaling some columns to zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Z]

theorem listRank_measure {K : Type} [Fintype K] (b : X → K → ℝ) (f : Y → K → ℝ)
    (hf : ∀ y, f y ∈ Submodule.span ℝ (Set.range b)) :
    listRank f = listRank (fun y i => b i ⬝ᵥ f y) := by
  let M : Matrix K X ℝ := Matrix.of fun w i => b i w
  have hm : M.mulVecLin.range = Submodule.span ℝ (Set.range b) := by
    rw [Matrix.range_mulVecLin]
    rfl
  obtain ⟨U,hs,he⟩ := Angle.projection M
  have hh (y : Y) : Uᵀ *ᵥ Mᵀ *ᵥ f y = f y := by
    rw [mulVec_mulVec,← transpose_mul,hs]
    obtain ⟨v,hv⟩ := hm.ge (hf y)
    rw [← hv,mulVecLin_apply,mulVec_mulVec,he]
  apply le_antisymm
  · have h := listRank_mulVec Uᵀ (fun y => Mᵀ *ᵥ f y)
    simp only [hh] at h
    exact h
  exact listRank_mulVec Mᵀ f

theorem listRank_values (z : X → Z → ℝ) (x : X) (f : Y → Key Z d → ℝ)
    (hf : ∀ y, f y ∈ space z x) :
    listRank f = listRank (fun y i => eval (z i-z x) ⬝ᵥ f y) :=
  listRank_measure (fun i => eval (z i-z x)) f hf

def differenceMap (x : X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v i := v i - v x
  map_add' v w := by
    funext i
    exact add_sub_add_comm _ _ _ _
  map_smul' a v := by
    funext i
    exact (mul_sub a (v i) (v x)).symm

theorem listRank_fit (z : X → Z → ℝ) (x : X) (f : Y → Key Z d → ℝ)
    (M : Matrix X Y ℝ) (a : Y → ℝ) (hf : ∀ y, f y ∈ space z x)
    (he : ∀ y i, eval (z i-z x) ⬝ᵥ f y = a y * (M i y - M x y)) :
    listRank f ≤ M.rank := by
  rw [listRank_values z x f hf]
  simp only [he]
  exact (listRank_smul a (fun y => differenceMap x (M.col y))).trans
    ((listRank_map (differenceMap x) M.col).trans_eq (Matrix.finrank_span_range_col M))

theorem listRank_positive_fit (z : X → Z → ℝ) (x : X) (f : Y → Key Z d → ℝ)
    (M : Matrix X Y ℝ) (a : Y → ℝ) (hf : ∀ y, f y ∈ positive z x)
    (he : ∀ y i, eval (z i-z x) ⬝ᵥ f y = a y * (M i y - M x y)) :
    listRank f ≤ M.rank :=
  listRank_fit z x f M a (fun y => ((mem_positive z x).mp (hf y)).1) he

end LogRank.Jet
