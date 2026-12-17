module

public import TaylorQuadrant
public import ExactElimination

@[expose] public section

/-! The computable field-valued pencil is entrywise tied to the genuine
confluent polynomial chart, including the actual appended row. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28

def toeplitzCoeff {K : Type*} [Zero K] {m : ℕ} (p : Fin m → K) (i j : Fin m) : K :=
  if j.val ≤ i.val then p ⟨i.val-j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0

def predIndex {m : ℕ} (i : Fin m) : Fin m :=
  ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩

def exactConfluentSum {K : Type*} [Ring K] {n : ℕ} (p : Fin (n+1) → K) (t : K) :
    Matrix (Fin (n+1) ⊕ Unit) (Fin (n+1) ⊕ Unit) K :=
  fun i j => match i,j with
    | .inl i,.inl j => toeplitzCoeff p i (predIndex j) * (j.val : K) -
        toeplitzCoeff p i (Fin.last n) * (n+1 : K)
    | .inl i,.inr _ => toeplitzCoeff p i (Fin.last n) * (n+1 : K)
    | .inr _,.inl j => t * ((j.val : K) - (n+1 : K))
    | .inr _,.inr _ => t * (n+1 : K)

def orderedTag (m : ℕ) (i : Fin (m+1)) : Fin m ⊕ Unit :=
  if h : i.val < m then .inl ⟨i.val,h⟩ else .inr ()

def exactConfluent {K : Type*} [Ring K] {n : ℕ} (p : Fin (n+1) → K) (t : K) :
    Matrix (Fin (n+2)) (Fin (n+2)) K :=
  (exactConfluentSum p t).submatrix (orderedTag (n+1)) (orderedTag (n+1))

theorem exactConfluent_map {K L : Type*} [Ring K] [Ring L] (f : K →+* L)
    {n : ℕ} (p : Fin (n+1) → K) (t : K) :
    (exactConfluent p t).map f = exactConfluent (fun i => f (p i)) (f t) := by
  ext i j : 1
  simp only [Matrix.map_apply,exactConfluent,Matrix.submatrix_apply]
  cases orderedTag (n+1) i <;> cases orderedTag (n+1) j <;>
    simp only [exactConfluentSum,map_sub,map_mul,map_add,map_one,map_natCast] <;>
    congr 1 <;> simp [toeplitzCoeff,apply_ite f]

noncomputable section

theorem companion_toeplitz {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) :
    companionPolynomial 0 p i j = toeplitzCoeff p i j := by
  rw [companionPolynomial_zero_apply]
  unfold toeplitzCoeff
  split_ifs with hij
  · let k : Fin m := ⟨i.val-j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [k]
      rw [if_pos (by omega)]
    · intro l _ h
      apply if_neg
      intro hl
      exact h (Fin.ext (show l.val=k.val by dsimp [k]; omega))
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega)]

theorem exactConfluentSum_physical {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) :
    exactConfluentSum p t = splitChartMatrix 0 p t := by
  ext i j : 1
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [splitChartMatrix_zero_old_old,companion_toeplitz,companion_toeplitz]
      rfl
    | inr j =>
      rw [splitChartMatrix_zero_old_last,companion_toeplitz]
      rfl
  | inr i =>
    change exactConfluentSum p t (Sum.inr i) j = t * ∑ k : Fin (n+1), splitRect 0 k j
    cases j with
    | inl j =>
      change t * ((j.val : ℝ)-(n+1)) = _
      congr 1
      simp only [splitRect,splitJet_zero_old,Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow,
        Finset.sum_sub_distrib]
      have hv (k : Fin (n+1)) : k.val = j.val-1 ↔ k = predIndex j := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hf (k : Fin (n+1)) : k.val = n ↔ k = Fin.last n := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp [hv,hf]
    | inr j =>
      change t * (n+1) = _
      congr 1
      simp only [splitRect,splitJet_zero_last,Polynomial.coeff_C_mul_X_pow]
      have hf (k : Fin (n+1)) : k.val = n ↔ k = Fin.last n := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp [hf]

theorem orderedTag_equiv (m : ℕ) (i : Fin (m+1)) : orderedTag m i = (confluentIndex m).symm i := by
  apply (confluentIndex m).injective
  rw [Equiv.apply_symm_apply]
  unfold orderedTag
  split_ifs with hi
  · exact Fin.ext (confluentIndex_left _)
  · exact Fin.ext ((confluentIndex_right ()).trans (by have := i.isLt; omega))

theorem exactConfluent_physical {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) :
    exactConfluent p t = confluentOrdered p t := by
  ext i j : 1
  simp only [exactConfluent,Matrix.submatrix_apply,exactConfluentSum_physical,orderedTag_equiv,
    confluentOrdered,Matrix.reindex_apply]

theorem confluent_coefficient_eq_ordered {n : ℕ} (c p : Fin (n+1) → ℝ) (t : ℝ) (j : ℕ) :
    plusCoefficient (confluentMatrix c (0,p,t)) j = plusCoefficient (confluentOrdered p t) j := by
  have H : confluentMatrix c (0,p,t) = splitChartMatrix 0 p t := by
    unfold confluentMatrix
    have H' : confluentNodes c (0,p,t) = (0 : Fin (n+1) → ℝ) := by funext i; simp [confluentNodes]
    rw [H']
  rw [H]
  unfold confluentOrdered plusCoefficient
  have HH : 1 + (X : ℝ[X]) • polyLift (reindex (confluentIndex (n+1)) (confluentIndex (n+1))
      (splitChartMatrix 0 p t)) =
      reindex (confluentIndex (n+1)) (confluentIndex (n+1))
        (1 + (X : ℝ[X]) • polyLift (splitChartMatrix 0 p t)) := by
    ext i k : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,polyLift,RingHom.mapMatrix_apply,
      Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.map_apply,Matrix.one_apply,
      (confluentIndex (n+1)).symm.injective.eq_iff]
  rw [HH, Matrix.det_reindex_self]

#print axioms IE28.exactConfluent_physical
#print axioms IE28.confluent_coefficient_eq_ordered

end
end IE28
