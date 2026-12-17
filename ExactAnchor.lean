module

public import ExactPencil

@[expose] public section

/-! Rational determinant samples certify the entire true characteristic
pencil, not just a single coefficient or a modular surrogate. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28

def anchorX (k : ℕ) : ℚ := (k : ℚ)/1024

def checkAnchor {n : ℕ} (p : Fin (n+1) → ℚ) (t R : ℚ) : Prop :=
  ∀ i : Fin (n+3),
    exactDet (n+2) (1 + anchorX i.val • exactConfluent p t) =
      some (1 + R * (anchorX i.val)^(n+1))

noncomputable section

def plusPencil {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ[X] :=
  det (1 + (X : ℝ[X]) • polyLift A)

theorem plusPencil_degree {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (plusPencil A).natDegree ≤ m := by
  unfold plusPencil
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  have hA (i j : Fin m) : ((1 + (X : ℝ[X]) • polyLift A) i j).natDegree ≤ 1 := by
    simp only [Matrix.add_apply,Matrix.smul_apply,polyLift,RingHom.mapMatrix_apply,
      Matrix.map_apply,Matrix.one_apply, smul_eq_mul]
    apply (Polynomial.natDegree_add_le _ _).trans
    have h₁ : (if i = j then (1 : ℝ[X]) else 0).natDegree ≤ 1 := by split <;> simp
    have h₂ : ((X : ℝ[X]) * C (A i j)).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    exact max_le h₁ h₂
  apply (Polynomial.natDegree_prod_le _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hA (σ i) i)).trans_eq (by simp)

theorem plusPencil_eval {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : ℝ) :
    (plusPencil A).eval z = det (1 + z • A) := by
  change (Polynomial.evalRingHom z) (det (1+(X : ℝ[X]) • polyLift A)) = det (1+z • A)
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i = j <;>
    simp [Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,polyLift,h] <;> ring

theorem checked_anchor_exact {n : ℕ} (p : Fin (n+1) → ℚ) (t R : ℚ)
    (h : checkAnchor p t R) :
    plusPencil (confluentOrdered (fun i => (p i : ℝ)) (t : ℝ)) =
      1 + C (R : ℝ)*X^(n+1) := by
  let A := confluentOrdered (fun i => (p i : ℝ)) (t : ℝ)
  let P := plusPencil A
  let Q : ℝ[X] := 1 + C (R : ℝ)*X^(n+1)
  have hQ : Q.natDegree ≤ n+2 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P-Q)
    (f := fun i : Fin (n+3) => (anchorX i.val : ℝ))
  · intro i j hE
    apply Fin.ext
    simpa [anchorX] using hE
  · intro i
    have Heq := exactDet_sound _ _ (h i)
    have Hl := congrArg (fun q : ℚ => (q : ℝ)) Heq
    have HT : ((1 + anchorX i.val • exactConfluent p t).map (Rat.castHom ℝ)) =
        1 + (anchorX i.val : ℝ) • A := by
      have H : (exactConfluent p t).map (Rat.castHom ℝ) = A := by
        rw [exactConfluent_map]
        exact exactConfluent_physical _ _
      ext k l : 1
      simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
      rw [← H]
      simp only [Matrix.map_apply]
      congr 2
      by_cases h : k = l <;> simp [Matrix.one_apply,h]
    change (Rat.castHom ℝ) _ = (Rat.castHom ℝ) _ at Hl
    rw [RingHom.map_det] at Hl
    change ((1+anchorX i.val • exactConfluent p t).map (Rat.castHom ℝ)).det = _ at Hl
    rw [HT] at Hl
    rw [Polynomial.eval_sub,show P.eval _ = _ from plusPencil_eval A _]
    simp only [Q,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    have hcast (q : ℚ) : (Rat.castHom ℝ) q = (q : ℝ) := rfl
    simp only [map_add,map_one,map_mul,map_pow] at Hl
    exact sub_eq_zero.mpr (by simpa only [hcast] using Hl)
  · simp only [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (plusPencil_degree A) hQ))

theorem checked_anchor_coefficients {n : ℕ} (p : Fin (n+1) → ℚ) (t R : ℚ)
    (h : checkAnchor p t R) :
    (∀ l : Fin n, plusCoefficient (confluentOrdered (fun i => (p i : ℝ)) t) (l.val+1) = 0) ∧
    plusCoefficient (confluentOrdered (fun i => (p i : ℝ)) t) (n+1) = R := by
  have H := checked_anchor_exact p t R h
  constructor
  · intro l
    change (plusPencil _).coeff _ = _
    rw [H]
    simp [Polynomial.coeff_one,Nat.ne_of_lt l.isLt]
  · change (plusPencil _).coeff _ = _
    rw [H]
    simp [Polynomial.coeff_one]

#print axioms IE28.checked_anchor_coefficients

end
end IE28
