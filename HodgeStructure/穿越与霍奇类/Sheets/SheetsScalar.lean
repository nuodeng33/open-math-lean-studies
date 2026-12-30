import SheetsFactors

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)} {M : Matrix ι κ ℤ}

def divisibleCols (M : Matrix ι κ ℤ) (d : ℤ) : Submodule ℤ (κ → ℤ) where
  carrier := {v | ∃ w, M *ᵥ v = d • w}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,by rw [Matrix.mulVec_add,hv,hw,smul_add]⟩
  smul_mem' := by
    rintro t a ⟨v,hv⟩
    exact ⟨t • v,by rw [mulVec_smul,hv,smul_comm]⟩

def through (M : Matrix ι κ ℤ) (d : ℤ) (S : Submodule ℤ (Tab ι)) :
    Submodule ℤ (Tab κ) where
  carrier := {B | ∃ A ∈ S, M * B * Mᵀ = d • A}
  zero_mem' := ⟨0,S.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨v,hv,he⟩ ⟨w,hw,hf⟩
    exact ⟨v+w,S.add_mem hv hw,by rw [Matrix.mul_add,Matrix.add_mul,he,hf,smul_add]⟩
  smul_mem' := by
    rintro t a ⟨v,hv,he⟩
    exact ⟨t • v,S.smul_mem t hv,by rw [Matrix.mul_smul,Matrix.smul_mul,he,smul_comm]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem initial (M : Matrix ι κ ℤ) (d : ℤ) (v : κ → ℤ) :
    d • v ∈ divisibleCols M d :=
  ⟨_, Matrix.mulVec_smul M d v⟩

omit [Fintype ι] [DecidableEq ι] in
theorem test_columns {d : ℤ} {B : Tab κ} {N : Matrix ι κ ℤ} (he : M * B = d • N) :
    ∀ i, B.col i ∈ divisibleCols M d := by
  intro i
  refine ⟨N.col i,?_⟩
  ext j
  simpa only [Matrix.mulVec,dotProduct,Matrix.col_apply,Matrix.mul_apply,
    Matrix.smul_apply,Pi.smul_apply] using (show (M * B) j i = (d • N) j i by rw [he])

omit [Fintype ι] [DecidableEq ι] in
theorem remove_int {a : ℤ} (ha : a ≠ 0) {x y : ι → ℤ} (he : a • x = a • y) :
    x = y := by
  ext i
  exact mul_left_cancel₀ ha (congrFun he i)

omit [Fintype ι] [DecidableEq ι] in
theorem remove_factor {a : ℤ} (ha : a ≠ 0) {x y : Tab ι} (he : a • x = a • y) :
    x = y := by
  ext i j
  exact mul_left_cancel₀ ha (congrArg (fun W => W i j) he)

end
end IntegralSheets
