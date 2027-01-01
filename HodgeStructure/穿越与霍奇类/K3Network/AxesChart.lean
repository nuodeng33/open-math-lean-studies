import AxesEven

namespace KSAxes
open Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq J]

def form (Q : Matrix I I K) (L : Matrix I J K) : Matrix J J K := Lᵀ * Q * L

omit [Fintype J] [DecidableEq J] in
theorem formSym (Q : Matrix I I K) (L : Matrix I J K) (hs : Qᵀ = Q) :
    (form Q L)ᵀ = form Q L := by
  rw [form, transpose_mul, transpose_mul, hs, transpose_transpose, Matrix.mul_assoc]

omit [DecidableEq J] in
theorem chart (Q F : Matrix I I K) (L : Matrix I J K) (A : Matrix J J K)
    (hf : Fᵀ * Q * F = Q) (h : F * L = L * A) : Aᵀ * form Q L * A = form Q L := by
  calc
    _ = (L * A)ᵀ * Q * (L * A) := by simp only [form, transpose_mul, Matrix.mul_assoc]
    _ = Lᵀ * (Fᵀ * Q * F) * L := by rw [← h]; simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hf,form]

theorem detectChart (Q F : Matrix I I K) (U : Matrix Unit I K)
    (L : Matrix I J K) (A : Matrix J J K) (hu : Detect F U) (h : F * L = L * A)
    (hn : (form Q L).det ≠ 0) : Detect A (U * L) := by
  intro v hv hu'
  have h0 : L *ᵥ v = 0 := by
    apply hu _ _ (by rw [mulVec_mulVec]; exact hu')
    rw [mulVec_mulVec v F L, h, ← mulVec_mulVec, mulVec_mulVec _ F L,
      h, ← mulVec_mulVec, hv]
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  rw [form, ← mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem regularChart [CharZero K] (Q F : Matrix I I K) (U : Matrix Unit I K)
    (L : Matrix I J K) (A : Matrix J J K)
    (he : Even (Fintype.card J)) (hs : Qᵀ = Q) (ho : Fᵀ * Q * F = Q)
    (hu : Detect F U) (h : F * L = L * A) (hn : (form Q L).det ≠ 0) :
    gap A ≠ 0 ∧ A.det = 1 :=
  regularGap (form Q L) A _ he (formSym Q L hs) hn (chart Q F L A ho h)
    (detectChart Q F U L A hu h hn)

end KSAxes
