module

public import EulerPhysical
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! At any genuine zero-spectrum matrix the constant adjugate of the
shifted pencil is the exact top nonzero candidate power. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem nilpotent_negative_adjugate (N : Matrix ι ι ℝ)
    (h : N.charpoly = X ^ Fintype.card ι) :
    (-N).adjugate = N^(Fintype.card ι-1) := by
  let d := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  have hN : N^d = 0 := by
    have H := N.aeval_self_charpoly
    rw [h,Polynomial.aeval_X_pow] at H
    exact H
  let A (z : ℝ) : Matrix ι ι ℝ := z • 1 - N
  let Q (z : ℝ) : Matrix ι ι ℝ := ∑ k ∈ Finset.range d, N^k*(z • (1 : Matrix ι ι ℝ))^(d-1-k)
  have hA : Continuous A := by
    change Continuous (fun z : ℝ => z • (1 : Matrix ι ι ℝ) - N)
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hQ : Continuous Q := by
    apply continuous_finsetSum _
    intro k _
    exact continuous_const.mul ((continuous_id.smul continuous_const).pow _)
  have hEq : (fun z => (A z).adjugate) = Q := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hA.matrix_adjugate hQ
    intro z hz
    have hz' : z ≠ 0 := hz
    have hdet : (A z).det = z^d := by
      have H := congrArg (Polynomial.eval z) h
      rw [Matrix.eval_charpoly,Polynomial.eval_pow,Polynomial.eval_X] at H
      have H' : Matrix.scalar ι z = z • 1 := by
        ext i j : 1
        by_cases hh : i=j <;> simp [Matrix.scalar,hh]
      rwa [H'] at H
    have hn : IsUnit (A z).det := isUnit_iff_ne_zero.mpr (by rw [hdet]; exact pow_ne_zero _ hz')
    have hG : (A z)*Q z = z^d • 1 := by
      have hc : Commute N (z • (1 : Matrix ι ι ℝ)) := by
        unfold Commute SemiconjBy
        simp
      have HG := hc.mul_neg_geom_sum₂ d
      change A z * Q z = _ at HG
      rw [smul_pow,one_pow,hN,sub_zero] at HG
      exact HG
    calc
      (A z).adjugate = (A z)⁻¹*((A z)*(A z).adjugate) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hn).symm
      _ = (A z)⁻¹*((A z)*Q z) := by rw [Matrix.mul_adjugate,hdet,hG]
      _ = Q z := Matrix.nonsing_inv_mul_cancel_left _ _ hn
  have H0 := congrFun hEq 0
  have hUnique : Q 0 = N^(d-1) := by
    unfold Q
    rw [Finset.sum_eq_single_of_mem (d-1) (Finset.mem_range.mpr (by omega))]
    · simp
    · intro b hb hb'
      have H : d-1-b ≠ 0 := by have := Finset.mem_range.mp hb; omega
      simp [zero_pow H]
  have ha0 : A 0 = -N := by simp [A]
  rw [ha0,hUnique] at H0
  exact H0

#print axioms IE28.nilpotent_negative_adjugate

end
end IE28
