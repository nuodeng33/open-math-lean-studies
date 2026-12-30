import ShortLift

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Matrix ι ι ℤ} {C : Matrix κ ι ℤ} {D : Matrix ι κ ℤ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem move_vec (C : Matrix κ ι ℤ) (x : ι → ℤ) :
    castVec (C *ᵥ x) = toR C *ᵥ castVec x :=
  funext (fun i => (Int.castRingHom ℝ).map_mulVec C x i)

omit [DecidableEq ι] in
theorem transported (h : Split Q C D) {m : κ → ℤ} (hm : m ≠ 0) :
    Cᵀ *ᵥ m ≠ 0 := by
  intro he
  apply hm
  have hf := congrArg (Dᵀ *ᵥ ·) he
  rwa [mulVec_zero,mulVec_mulVec,← transpose_mul,h.back,transpose_one,one_mulVec] at hf

omit [DecidableEq ι] in
theorem respects (h : Split Q C D) (hp : (toR Q).PosSemidef)
    (m : κ → ℤ) {x : ι → ℝ} (hx : toR Q *ᵥ x = 0) :
    castVec (Cᵀ *ᵥ m) ⬝ᵥ x = 0 := by
  rw [move_vec,toR_transpose,mulVec_transpose,←dotProduct_mulVec,recover_null h hp hx,
    dotProduct_zero]

variable {τ : Type*} [Fintype τ]
theorem witness (A : Matrix τ ι ℝ) (hp : (toR Q).PosSemidef) (hn : Q ≠ 0) :
    ∃ z : ι → ℤ, z ≠ 0 ∧
      (∀ x : ι → ℝ, toR Q *ᵥ x = 0 → castVec z ⬝ᵥ x = 0) ∧
      (A *ᵥ castVec z) ⬝ᵥ (A *ᵥ castVec z) ≤ (A * toR Q * Aᵀ).trace := by
  obtain ⟨n,hp0,C,D,h⟩ := split_coordinates hn
  let _ : Nonempty (Fin n) := ⟨⟨0,hp0⟩⟩
  obtain ⟨_,hs,hd,he⟩ := lift_section h hp
  obtain ⟨m,hm,ha⟩ := find_vector (A * (toR C)ᵀ) hs hd
  refine ⟨Cᵀ *ᵥ m,transported h hm, fun x => respects h hp m,?_⟩
  rw [move_vec,toR_transpose,mulVec_mulVec]
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc, Matrix.mul_assoc A,
    Matrix.mul_assoc A,he] at ha
  exact ha

end
end TestCost
