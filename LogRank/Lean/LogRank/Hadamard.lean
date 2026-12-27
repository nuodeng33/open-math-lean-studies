module

public import LogRank.Splice
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
A rank-dependent determinant estimate for entrywise approximation.
Rotate the columns so that all but q columns of the approximant vanish.
Weight the first group by ε and apply AM–GM to the Gram eigenvalues.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open Matrix Finset

variable {n q : ℕ} {ε : ℝ}

private theorem det_sq_le_of_trace {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hn : 0 < n) (ht : (A * Aᵀ).trace ≤ t * (n : ℝ)) :
    A.det ^ 2 ≤ t ^ n := by
  have hs := isHermitian_mul_conjTranspose_self A
  have hz (i : Fin n) (_ : i ∈ univ) : 0 ≤ hs.eigenvalues i :=
    eigenvalues_self_mul_conjTranspose_nonneg A i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) hs.eigenvalues
    (by intros; exact zero_le_one) (by simpa using hn') hz
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hsum : (∑ i, hs.eigenvalues i) ≤ t * (n : ℝ) := by
    have hh := hs.trace_eq_sum_eigenvalues
    simp only [conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,id_eq] at hh
    exact hh.symm.trans_le ht
  have hp : 0 ≤ ∏ i, hs.eigenvalues i := prod_nonneg hz
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _)
    (h.trans ((div_le_iff₀ hn').mpr hsum)) n
  rw [Real.rpow_inv_natCast_pow hp hn.ne'] at hpow
  have hd := hs.det_eq_prod_eigenvalues
  simp only [det_mul,det_conjTranspose,star_trivial,RCLike.ofReal_real_eq_id,id_eq] at hd
  rw [sq]
  exact hd.trans_le hpow

private theorem rotated_columns (B : Matrix (Fin n) (Fin n) ℝ) (hb : B.rank ≤ q)
    (hq : q ≤ n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)),
      U * Uᵀ = 1 ∧ S.card = q ∧ ∀ i j, j ∉ S → (B * U) i j = 0 := by
  classical
  have hs := isHermitian_conjTranspose_mul_self B
  let U : Matrix (Fin n) (Fin n) ℝ := hs.eigenvectorUnitary
  let T := univ.filter fun i => hs.eigenvalues i ≠ 0
  have hT : T.card ≤ q := by
    have h := hs.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype,rank_conjTranspose_mul_self] at h
    exact h.symm.trans_le hb
  obtain ⟨S,hTS,_,hS⟩ := exists_subsuperset_card_eq (subset_univ T) hT (by simpa using hq)
  refine ⟨U,S,?_,hS,fun i j hj => ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have he : hs.eigenvalues j = 0 := by
    by_contra h
    exact hj (hTS (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hv := hs.mulVec_eigenvectorBasis j
  rw [he,zero_smul] at hv
  exact congrFun ((conjTranspose_mul_self_mulVec_eq_zero B _).mp hv) i

private theorem trace_square (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,sq]

private theorem rotated_sum {U : Matrix (Fin n) (Fin n) ℝ}
    (hu : U * Uᵀ = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (A * U) i j ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← trace_square,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,one_mul,
    trace_square]

private theorem sum_square_le {A : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (ha : ∀ i j, |A i j| ≤ c) :
    ∑ i, ∑ j, A i j ^ 2 ≤ (n : ℝ)^2 * c^2 := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, c^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha i j) _
    _ = _ := by simp; ring

/-- The scale ε weights the q directions containing the rotated approximant.
The two budgets α and β bound the mean squared row lengths of M and M−B. -/
theorem weighted_squared_det_bound {M B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hn : 0 < n) (hq : q ≤ n)
    (hm : ∑ i, ∑ j, M i j ^ 2 ≤ α * n) (hb : B.rank ≤ q)
    (he : ∑ i, ∑ j, (M i j - B i j)^2 ≤ β * n) :
    |M.det|^2 * (ε^q)^2 ≤ (α * ε^2 + β)^n := by
  obtain ⟨U,S,hu,hs,hzero⟩ := rotated_columns B hb hq
  let w (j : Fin n) := if j ∈ S then ε else 1
  let A := M * U * diagonal w
  have hM := (rotated_sum hu M).trans_le hm
  have hE := (rotated_sum hu (M-B)).trans_le he
  have ht : (A * Aᵀ).trace ≤ (α * ε^2 + β) * n := by
    rw [trace_square]
    calc
      _ ≤ ∑ i, ∑ j, ((M * U) i j ^ 2 * ε^2 + ((M-B) * U) i j ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        unfold A
        rw [Matrix.mul_diagonal,mul_pow]
        by_cases hj : j ∈ S
        · rw [show w j = ε from ite_eq_left hj]
          exact le_add_of_nonneg_right (sq_nonneg _)
        rw [show w j = 1 from ite_eq_right hj,one_pow,mul_one,sub_mul,Matrix.sub_apply,hzero i j hj,
          sub_zero]
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (∑ i, ∑ j, (M * U) i j ^ 2) * ε^2 + ∑ i, ∑ j, ((M-B) * U) i j ^ 2 := by
        simp only [Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ (α*n) * ε^2 + β*n :=
        add_le_add (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) hE
      _ = _ := by ring
  have hd : U.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hu
    rwa [det_mul,det_transpose,det_one,← sq] at h
  have hw : (diagonal w).det = ε^q := by
    rw [det_diagonal,show w = (fun j => if j ∈ S then ε else 1) from rfl,
      Finset.prod_ite_mem univ S (fun _ => ε),univ_inter,prod_const,hs]
  have h := det_sq_le_of_trace hn ht
  unfold A at h
  rw [det_mul,det_mul,hw,mul_pow,mul_pow,hd,mul_one] at h
  rw [sq_abs]
  exact h

/-- A bound in terms of the mean squared entrywise error δ. -/
theorem squared_det_bound_frobenius {n q : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hn : 0 < n) (hq : q ≤ n) (hδ : 0 < δ)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1) (hb : B.rank ≤ q)
    (he : ∑ i, ∑ j, (M i j - B i j)^2 ≤ (n:ℝ)^2 * δ) :
    |M.det|^2 ≤ (2*(n:ℝ))^n * δ^(n-q) := by
  have hm' : ∑ i, ∑ j, M i j ^ 2 ≤ (n:ℝ) * n := by
    have h := sum_square_le (A := M) (c := 1) (fun i j => by
      rcases hm i j with h|h <;> simp [h])
    simpa only [one_pow,mul_one,sq] using h
  have he' : ∑ i, ∑ j, (M i j - B i j)^2 ≤ ((n:ℝ) * δ) * n :=
    he.trans (le_of_eq (by ring))
  have h := weighted_squared_det_bound (ε := Real.sqrt δ) hn hq hm' hb he'
  rw [← pow_mul, Nat.mul_comm q 2, pow_mul, Real.sq_sqrt hδ.le, ← two_mul, ← mul_assoc,
    mul_pow] at h
  apply le_of_mul_le_mul_right _ (pow_pos hδ q)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hq]
  exact h

/-- If a Boolean square matrix is entrywise within ε of a matrix
of rank at most q, its squared determinant loses two powers of ε
for each missing rank. -/
theorem squared_det_bound {n q : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hn : 0 < n) (hq : q ≤ n) (hε : 0 < ε)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1) (hb : B.rank ≤ q)
    (he : ∀ i j, |M i j - B i j| ≤ ε) :
    |M.det|^2 ≤ (2*(n:ℝ))^n * ε^(2*(n-q)) := by
  rw [pow_mul ε 2 (n-q)]
  exact squared_det_bound_frobenius hn hq (pow_pos hε 2) hm hb
    (sum_square_le (A := M-B) he)

/-- Frobenius error at most √n / 4. -/
theorem squared_det_bound_small {n q : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hq : q ≤ n)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1) (hb : B.rank ≤ q)
    (he : ∑ i, ∑ j, (M i j - B i j)^2 ≤ (n:ℝ)/16) :
    |M.det|^2 ≤ (2*(n:ℝ))^n * (1/(16*(n:ℝ)))^(n-q) := by
  apply squared_det_bound_frobenius hn hq (by positivity) hm hb
  exact he.trans (le_of_eq (by field_simp))

end LogRank
