import SheetsFrame

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)} {M : Matrix ι κ ℤ}

omit [Fintype ι] [DecidableEq ι] in
theorem sandwich_square (M : Matrix ι κ ℤ) (v : κ → ℤ) :
    M * square v * Mᵀ = square (M *ᵥ v) := by
  rw [square,square,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

omit [Fintype ι] [DecidableEq ι] in
theorem change_frame (hm : frame L M) {A : Tab ι}
    (ha : A ∈ exactly L 1) : ∃ B : Tab κ, Bᵀ = B ∧ M * B * Mᵀ = A := by
  induction ha using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t,v,ht,hv,rfl⟩ := h
    obtain rfl := Nat.eq_one_of_dvd_one ht
    have h : v ∈ L := by simpa using hv
    obtain ⟨w,rfl⟩ := (hm.2 _).mp h
    refine ⟨square w,?_,by rw [sandwich_square];simp⟩
    ext i j
    simp [square,vecMulVec_apply,mul_comm]
  | zero => exact ⟨0,transpose_zero,by simp⟩
  | add a b _ _ ih ij =>
    obtain ⟨B,hB,rfl⟩ := ih
    obtain ⟨C,hC,rfl⟩ := ij
    exact ⟨B+C,by rw [transpose_add,hB,hC],by rw [Matrix.mul_add,Matrix.add_mul]⟩
  | smul t a _ ih =>
    obtain ⟨B,hB,rfl⟩ := ih
    exact ⟨t • B,by rw [transpose_smul,hB],by rw [Matrix.mul_smul, Matrix.smul_mul]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem divisible (hm : frame L M) {A : Tab ι} {d : ℤ} (ha : A ∈ plane L)
    {B : Tab κ} (hs : Bᵀ = B) (he : M * B * Mᵀ = d • A) :
    ∃ N : Matrix ι κ ℤ, M * B = d • N := by
  obtain ⟨W,rfl⟩ := coefficient hm ha
  rw [Matrix.mul_assoc,←Matrix.mul_smul] at he
  have hw := congrArg Matrix.transpose (cancel_frame hm he)
  rw [transpose_mul,transpose_transpose,hs,transpose_smul] at hw
  exact ⟨_,hw⟩

end
end IntegralSheets
