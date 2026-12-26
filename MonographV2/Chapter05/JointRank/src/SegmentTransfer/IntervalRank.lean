import SegmentTransfer.RankLift

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit
noncomputable section

variable {I : Type} [Fintype I]

abbrev Slot (w : I → ℕ) := Σ i, Fin (w i)

def position (z w : I → ℕ) (s : Slot w) := z s.1 + s.2.val

def assemble (R : ℕ) (z : I → ℕ) (η : ℝ) (b : I → ℝ[X]) : ℝ[X] :=
  ∑ i, C (η ^ (R - z i)) * X ^ z i * b i

private def apart (z w : I → ℕ) (b : I → ℝ[X]) (s : Slot w) : ℝ[X] :=
  ∑ i, if z i ≤ position z w s then
    C ((b i).coeff (position z w s - z i)) * X ^ (z s.1 - z i)
    else 0

private lemma apart_zero {z w : I → ℕ}
    (disj : ∀ i j, i ≠ j → z i + w i ≤ z j ∨ z j + w j ≤ z i)
    (pos : ∀ i, 0 < w i)
    (b : I → ℝ[X]) (s : Slot w) :
    (apart z w b s).eval 0 = (b s.1).coeff s.2.val := by
  unfold apart
  rw [eval_finsetSum, Finset.sum_eq_single s.1]
  · simp [position]
  · intro i _ hne
    have hi := disj i s.1 hne
    have hw := pos i
    have hs := s.2.isLt
    unfold position
    split_ifs
    · have ht : 0 < z s.1 - z i := by omega
      rw [eval_mul, eval_pow, eval_X, zero_pow ht.ne', mul_zero]
    · exact eval_zero
  · simp

private lemma apart_eval {R : ℕ} {z w : I → ℕ}
    (disj : ∀ i j, i ≠ j → z i + w i ≤ z j ∨ z j + w j ≤ z i)
    (cap : ∀ i, z i ≤ R)
    (b : I → ℝ[X]) (s : Slot w) (η : ℝ) :
    (assemble R z η b).coeff (position z w s) =
      η ^ (R - z s.1) * (apart z w b s).eval η := by
  unfold apart assemble
  rw [finsetSum_coeff, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hi : z i ≤ position z w s
  · have hle : z i ≤ z s.1 := by
      by_cases he : i = s.1
      · exact he ▸ le_rfl
      have hd := disj i s.1 he
      have hs := s.2.isLt
      unfold position at hi
      omega
    have hpow : R - z i = R - z s.1 + (z s.1 - z i) := by have := cap s.1; omega
    rw [ite_eq_left hi, ite_eq_left hi, eval_mul, eval_pow, eval_C, eval_X, hpow, pow_add]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi, eval_zero, mul_zero, mul_zero]

/-- Rank at zero on the separately truncated pieces survives assembly, even
when a column controls several output intervals with different starts. -/
lemma separate_rank {R : ℕ} {z w : I → ℕ}
    (disj : ∀ i j, i ≠ j → z i + w i ≤ z j ∨ z j + w j ≤ z i)
    (pos : ∀ i, 0 < w i) (cap : ∀ i, z i ≤ R)
    {V : Type} (b : V → I → ℝ[X])
    (onto : ∀ y : Slot w → ℝ, ∃ v, ∀ s : Slot w, (b v s.1).coeff s.2.val = y s) :
    ∃ η : ℝ, η ≠ 0 ∧ ∀ y : Slot w → ℝ,
      ∃ (v : Slot w → V) (a : Slot w → ℝ), ∀ s : Slot w,
        ∑ j, a j * (assemble R z η (b (v j))).coeff (position z w s) = y s := by
  classical
  choose v hv using fun j : Slot w => onto (fun s => if s = j then 1 else 0)
  let M : Matrix (Slot w) (Slot w) ℝ[X] := Matrix.of fun s j => apart z w (b (v j)) s
  have hM : M.map (Polynomial.eval 0) = 1 := by
    ext s j
    simp only [M, Matrix.map_apply, Matrix.of_apply, apart_zero disj pos, hv,
      Matrix.one_apply]
  have hdet : M.det.eval 0 ≠ 0 := by
    change (evalRingHom (0 : ℝ)) M.det ≠ 0
    rw [RingHom.map_det]
    change (M.map (Polynomial.eval 0)).det ≠ 0
    rw [hM, Matrix.det_one]; exact one_ne_zero
  obtain ⟨η, hη, hMη⟩ := exists_ne_zero_eval_ne_zero hdet
  refine ⟨η, hη, fun y => ?_⟩
  let T := M.map (Polynomial.eval η)
  have hT : IsUnit T.det := by
    change (evalRingHom η) M.det ≠ 0 at hMη
    rw [RingHom.map_det] at hMη
    exact isUnit_iff_ne_zero.mpr hMη
  let y' : Slot w → ℝ := fun s => y s / η ^ (R - z s.1)
  let a := T⁻¹.mulVec y'
  have hsol : T.mulVec a = y' := by
    dsimp only [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
  refine ⟨v, a, fun s => ?_⟩
  calc
    _ = η ^ (R - z s.1) * T.mulVec a s := by
      simp only [Matrix.mulVec, dotProduct, T, M, Matrix.map_apply, Matrix.of_apply,
        apart_eval disj cap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = y s := by rw [hsol]; exact mul_div_cancel₀ _ (pow_ne_zero _ hη)

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
