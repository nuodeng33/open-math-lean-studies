import SheetsPeriod

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)} {M : Matrix ι κ ℤ}

omit [Fintype ι] [DecidableEq ι] in
theorem cancel_both (hm : frame L M) {A B : Tab κ}
    (he : M*A*Mᵀ = M*B*Mᵀ) : A = B := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at he
  have hw := congrArg Matrix.transpose (cancel_frame hm he)
  rw [transpose_mul,transpose_mul,transpose_transpose] at hw
  apply Matrix.transpose_injective
  ext i j
  have h : M *ᵥ Aᵀ.col j = M *ᵥ Bᵀ.col j := by
    ext k
    simpa only [Matrix.mulVec,dotProduct,Matrix.col_apply,Matrix.mul_apply] using
      (show (M*Aᵀ) k j = (M*Bᵀ) k j by rw [hw])
  exact congrFun (hm.1 h) i

omit [Fintype ι] [DecidableEq ι] in
theorem factor_on_frame (hm : frame L M) {v : ι → ℤ} {x : κ → ℤ} {t d : ℕ}
    (hx : M *ᵥ x = (t : ℤ) • v)
    (ha : (d : ℤ) • ((t : ℤ) • square v) ∈ exactly L 1) :
    ∀ i, (t : ℤ) ∣ (d : ℤ) * ((x i)*(x i)) := by
  obtain ⟨B,_,he⟩ := change_frame hm ha
  have hm' : (d : ℤ) • square x = (t : ℤ) • B := by
    apply cancel_both hm
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,he,
      sandwich_square,hx,square_scale,mul_comm (d : ℤ),mul_smul]
  intro i
  exact ⟨B i i,congrArg (fun W => W i i) hm'⟩

end
end IntegralSheets
