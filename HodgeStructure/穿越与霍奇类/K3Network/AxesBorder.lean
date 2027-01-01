import AxesBlock
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

theorem oddDet (A : Matrix I I K) (ha : Aᵀ = -A)
    (ho : Odd (Fintype.card I)) : A.det = 0 := by
  have e := A.det_transpose
  rw [ha, Matrix.det_neg, ho.neg_one_pow, neg_one_mul] at e
  have h : (2 : K) * A.det = 0 := by
    rw [two_mul]
    nth_rw 2 [← e]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

omit [CharZero K] [DecidableEq I] in
theorem killBorder (A : Matrix I I K) (U : Matrix Unit I K) (x v : I → K)
    (y : Unit → K) (ha : Aᵀ = -A) (hx : A *ᵥ x + Uᵀ *ᵥ y = 0)
    (hv : A *ᵥ v = 0) (hu : U *ᵥ v ≠ 0) : y = 0 := by
  have hi : (U *ᵥ v) () ≠ 0 := by
    intro he
    exact hu (funext (fun i => by cases i; exact he))
  have h := congrArg (fun z => v ⬝ᵥ z) hx
  have he : v ᵥ* A = 0 := by
    rw [← mulVec_transpose, ha, Matrix.neg_mulVec, hv, neg_zero]
  change v ⬝ᵥ (A *ᵥ x + Uᵀ *ᵥ y) = v ⬝ᵥ (0 : I → K) at h
  rw [dotProduct_add, dotProduct_mulVec, he, zero_dotProduct, zero_add, dotProduct_mulVec,
    vecMul_transpose, dotProduct_zero] at h
  have h0 : (U *ᵥ v) () * y () = 0 := by simpa [dotProduct] using h
  funext i
  cases i
  exact (mul_eq_zero.mp h0).resolve_left hi

theorem evenDet (A : Matrix I I K) (U : Matrix Unit I K)
    (ha : Aᵀ = -A) (he : Even (Fintype.card I))
    (hk : ∀ v, A *ᵥ v = 0 → U *ᵥ v = 0 → v = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let B := Matrix.fromBlocks A Uᵀ (-U) (0 : Matrix Unit Unit K)
  have hb : Bᵀ = -B := by
    ext (i|i) (j|j) <;> simp [B]
    exact congrArg (fun D => D i j) ha
  have ho : Odd (Fintype.card (I ⊕ Unit)) := by
    rw [Fintype.card_sum, Fintype.card_unit]
    exact he.add_odd odd_one
  obtain ⟨w,hw,hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (oddDet B hb ho)
  dsimp only [B] at hw0
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec] at hw0
  have hx : A *ᵥ (w ∘ Sum.inl) + Uᵀ *ᵥ (w ∘ Sum.inr) = 0 :=
    funext (fun i => congrFun hw0 (.inl i))
  have hz : -(U *ᵥ (w ∘ Sum.inl)) = 0 :=
    funext (fun i => congrFun hw0 (.inr i))
  have hy := killBorder A U _ v _ ha hx hm (fun h' => hv (hk _ hm h'))
  rw [hy, Matrix.mulVec_zero, add_zero] at hx
  have xx := hk _ hx (neg_eq_zero.mp hz)
  apply hw
  funext i
  cases i with
  | inl i => exact congrFun xx i
  | inr i => exact congrFun hy i

end KSAxes
