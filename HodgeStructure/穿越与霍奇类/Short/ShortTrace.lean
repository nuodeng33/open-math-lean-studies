import ShortSquare

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ]

theorem weighted (A : Matrix κ ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (h : Aᵀ * A = diagonal d) (x : ι → ℝ) (hx : x ∈ Set.Icc (-1) 1) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (A * Aᵀ).trace := by
  have e : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ * A) *ᵥ x := by
    rw [← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]
  rw [e,trace_mul_comm,h,trace_diagonal]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  have hl : -1 ≤ x i := hx.1 i
  have hr : x i ≤ 1 := hx.2 i
  nlinarith [mul_nonneg (hd i) (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl))]

theorem find_vector [Nonempty ι] (B : Matrix κ ι ℝ)
    {S : Matrix ι ι ℝ} (hp : S.PosSemidef) (hd : 1 ≤ S.det) :
    ∃ m : ι → ℤ, m ≠ 0 ∧
      (B *ᵥ castVec m) ⬝ᵥ (B *ᵥ castVec m) ≤ (B * S * Bᵀ).trace := by
  obtain ⟨A,ha⟩ := root_matrix hp
  obtain ⟨U,hu,d,hp',he⟩ := orthogonalize (B * A)
  have hb : A * U * (A * U)ᵀ = S := by
    rw [transpose_mul,←mul_assoc,mul_assoc A,hu,mul_one,ha]
  have hl : 1 ≤ |(A * U).det| := by
    have ht := congrArg Matrix.det hb
    rw [det_mul,det_transpose] at ht
    rw [← ht] at hd
    nlinarith [sq_abs (A * U).det,abs_nonneg (A * U).det]
  obtain ⟨m,x,hm,hx,hv⟩ := cube (A * U) hl
  refine ⟨m,hm,?_⟩
  have hg := weighted _ hp' he x hx
  rw [Matrix.mul_assoc B A,←mulVec_mulVec,hv,transpose_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc B,hb] at hg
  exact hg

end
end TestCost
