module

public import SevenMarkPivotCertificate
public import WeakJacobianExpression
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Chapter10.SevenMarkRationalCertificate
open Matrix

def C : Matrix Ix (Fin 2) ℚ := fun i j => entry kernelColumns i j
def E : Matrix Ix (Fin 2) ℚ := fun i j => if i.val = 43 + j.val then 1 else 0
def N : Matrix (Fin 7) Ix ℚ := fun i j => entry normalRows i j
def A : Matrix (Fin 7) (Fin 2) ℚ := fun i j => entry reducedRows i j

private theorem fold_range (f : ℕ → ℚ) (n : ℕ) :
    (List.range n).foldl (fun s k => s + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]; rfl

theorem pivot_columns : rationalPivot * C = E := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 45, entry top i k * entry kernelColumns k j) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => entry top i k * entry kernelColumns k j)]
  rw [← fold_range]
  exact kernelColumns_correct i j

theorem normal_columns : N * C = A := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 45, entry normalRows i k * entry kernelColumns k j) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => entry normalRows i k * entry kernelColumns k j)]
  rw [← fold_range]
  exact reducedRows_correct i j

def stackPair (i j : Fin 7) : Matrix Ix Ix ℚ := fun k l =>
  if k.val < 43 then rationalPivot k l
  else if k.val = 43 then N i l else N j l

theorem stackPair_kernel (i j : Fin 7) (hne : i ≠ j) (w : Ix → ℚ)
    (hz : stackPair i j *ᵥ w = 0) : w = 0 := by
  let v : Fin 2 → ℚ := fun k => (rationalPivot *ᵥ w) ⟨43+k.val,by omega⟩
  have htop (k : Ix) (hk : k.val < 43) : (rationalPivot *ᵥ w) k = 0 := by
    have h := congrFun hz k
    simpa [Matrix.mulVec, dotProduct, stackPair, hk] using h
  have hq : rationalPivot *ᵥ w = E *ᵥ v := by
    funext k
    simp only [Matrix.mulVec, dotProduct, E, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.add_zero, Nat.reduceAdd]
    by_cases h : k.val < 43
    · have h1 : k.val ≠ 43 := by omega
      have h2 : k.val ≠ 44 := by omega
      have ht : ∑ x : Ix, rationalPivot k x * w x = 0 := htop k h
      simp [h1, h2, ht]
    · have h1 : k.val = 43 ∨ k.val = 44 := by omega
      rcases h1 with h1 | h1
      · have he : k = (43 : Ix) := Fin.ext h1
        rw [he]
        simp [v, Matrix.mulVec, dotProduct]
      · have he : k = (44 : Ix) := Fin.ext h1
        rw [he]
        simp [v, Matrix.mulVec, dotProduct]
  have w_eq : w = C *ᵥ v := by
    apply Matrix.mulVec_injective_of_det_ne_zero rationalPivot_det_ne_zero
    rw [Matrix.mulVec_mulVec, pivot_columns]
    exact hq
  have hi : (N *ᵥ w) i = 0 := by
    have h := congrFun hz (43 : Ix)
    simpa [Matrix.mulVec, dotProduct, stackPair] using h
  have hj : (N *ᵥ w) j = 0 := by
    have h := congrFun hz (44 : Ix)
    simpa [Matrix.mulVec, dotProduct, stackPair] using h
  rw [w_eq, Matrix.mulVec_mulVec, normal_columns] at hi hj
  have hi' : A i 0 * v 0 + A i 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  have hj' : A j 0 * v 0 + A j 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hj
  have hd : A i 0 * A j 1 - A j 0 * A i 1 ≠ 0 := allDistinctPairMinors i j hne
  have hv0 : v 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination A j 1 * hi' - A i 1 * hj'
  have hv1 : v 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination A i 0 * hj' - A j 0 * hi'
  have hv : v = 0 := by
    funext k
    fin_cases k
    · exact hv0
    · exact hv1
  rw [w_eq, hv, Matrix.mulVec_zero]

theorem allRationalPairs_det_ne_zero (i j : Fin 7) (h : i ≠ j) :
    (stackPair i j).det ≠ 0 := by
  intro hd
  obtain ⟨w, hw, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := stackPair i j)).mpr hd
  exact hw (stackPair_kernel i j h w hz)

theorem allRealPairs_det_ne_zero (i j : Fin 7) (h : i ≠ j) :
    ((Rat.castHom ℝ).mapMatrix (stackPair i j)).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact (Rat.cast_ne_zero.mpr (allRationalPairs_det_ne_zero i j h))

#print axioms allRealPairs_det_ne_zero
#print axioms pivot_columns
#print axioms normal_columns
#print axioms stackPair_kernel
#print axioms allRationalPairs_det_ne_zero
end Chapter10.SevenMarkRationalCertificate
