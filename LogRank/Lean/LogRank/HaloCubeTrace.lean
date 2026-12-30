module

public import LogRank.HaloCubeSigns

/-! Compare a rectangular matrix sign sum with its scalar counterpart.
The order of the matrix factors is kept fixed in every word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix
open scoped Classical

variable {r d : ℕ} {I J A : Type} [Fintype I] [Fintype J]

def bounded (M : Matrix J I ℝ) (a : ℝ) : Prop :=
  ∀ v : I → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ a * (v ⬝ᵥ v)

theorem bounded.transposed {M : Matrix J I ℝ} {a : ℝ} (h : bounded M a)
    (ha : 0 ≤ a) : bounded Mᵀ a := by
  intro v
  have ht := (Angle.cs v (M *ᵥ (Mᵀ *ᵥ v))).trans
    (mul_le_mul_of_nonneg_left (h _) (Angle.nn v))
  rw [dotProduct_mulVec, ← mulVec_transpose] at ht
  rcases (Angle.nn (Mᵀ *ᵥ v)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg ha (Angle.nn _)
  exact (mul_le_mul_iff_left₀ hp).mp (by rw [sq] at ht; linarith only [ht])

private theorem chain_bound (M : A → Matrix I I ℝ) (c : A → ℝ)
    (h : ∀ j, bounded (M j) ((c j)^2)) (w : Fin d → A) :
    bounded (Periods.chain M w) ((∏ i, c (w i))^2) := by
  induction d with
  | zero =>
    intro v
    simp [Periods.chain]
  | succ d ih =>
    intro v
    rw [Periods.chain, ← mulVec_mulVec, Fin.prod_univ_succ, mul_pow, mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left
      (ih (fun i : Fin d => w i.succ) v) (sq_nonneg _))

private theorem trace_bound {M : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : bounded M (c^2)) : M.trace ≤ (Fintype.card I:ℝ) * c := by
  have hd (i : I) : M i i ≤ c := by
    have hh := h (Pi.single i 1)
    rw [mulVec_single_one] at hh
    have ht : M i i ^ 2 ≤ c^2 := by
      apply le_trans (b := M.col i ⬝ᵥ M.col i)
      · rw [dotProduct, sq]
        exact single_le_sum (f := fun j => M.col i j * M.col i j)
          (fun _ _ => mul_self_nonneg _) (mem_univ i)
      simpa using hh
    nlinarith only [hc, ht]
  simpa only [Matrix.trace, diag_apply, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => hd i

private theorem chain_scale (M : A → Matrix I I ℝ) (s : A → ℝ)
    (w : Fin d → A) :
    Periods.chain (fun i => s i • M i) w = (∏ i, s (w i)) • Periods.chain M w := by
  induction d with
  | zero => simp [Periods.chain]
  | succ d ih =>
    rw [Periods.chain, Periods.chain, ih, Fin.prod_univ_succ, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]

def matrixSum (L : Fin r → Matrix J I ℝ) (x : Fin r → Bool) : Matrix J I ℝ :=
  ∑ j, bitSign x j • L j

omit [Fintype I] in
private theorem square_expand (L : Fin r → Matrix J I ℝ) (x : Fin r → Bool) :
    (matrixSum L x)ᵀ * matrixSum L x =
    ∑ p : Fin r × Fin r, pairSign x p • ((L p.1)ᵀ * L p.2) := by
  rw [matrixSum, transpose_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pairSign, mul_comm (bitSign x i)]

private theorem scalar_expand (c : Fin r → ℝ) (x : Fin r → Bool) (d : ℕ) :
    scalarSum c x ^ (2*d) =
      ∑ w : Fin d → Fin r × Fin r, (∏ i, pairSign x (w i)) *
        ∏ i, (c (w i).1 * c (w i).2) := by
  have he : scalarSum c x ^ 2 =
      ∑ p : Fin r × Fin r, pairSign x p * (c p.1 * c p.2) := by
    rw [scalarSum, sq, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [pairSign]
    ring
  rw [pow_mul, he, Fintype.sum_pow]
  simp only [prod_mul_distrib]

theorem trace_compare (L : Fin r → Matrix J I ℝ) (c : Fin r → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (∑ x, (((matrixSum L x)ᵀ * matrixSum L x)^d).trace) ≤
       (Fintype.card I:ℝ) * ∑ x, scalarSum c x ^ (2*d) := by
  let M (p : Fin r × Fin r) := (L p.1)ᵀ * L p.2
  let C (p : Fin r × Fin r) := c p.1 * c p.2
  have hb (p : Fin r × Fin r) : bounded (M p) ((C p)^2) := by
    intro v
    dsimp only [M, C]
    rw [← mulVec_mulVec, mul_pow, mul_assoc]
    exact ((hl p.1).transposed (sq_nonneg _) _).trans
      (mul_le_mul_of_nonneg_left (hl p.2 v) (sq_nonneg _))
  have he (x : Fin r → Bool) :
      (((matrixSum L x)ᵀ * matrixSum L x)^d).trace =
      ∑ w : Fin d → Fin r × Fin r,
        (∏ i, pairSign x (w i)) * (Periods.chain M w).trace := by
    rw [square_expand, ← Periods.chain_sum (fun p => pairSign x p • M p), Matrix.trace_sum]
    simp only [chain_scale, trace_smul, smul_eq_mul]
  simp_rw [he, scalar_expand]
  rw [sum_comm, sum_comm (f := fun x (w : Fin d → Fin r × Fin r) =>
    (∏ i, pairSign x (w i)) * ∏ i, (c (w i).1 * c (w i).2)), mul_sum]
  apply sum_le_sum
  intro w _
  rw [← sum_mul, ← sum_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (trace_bound (prod_nonneg fun i _ => mul_nonneg (hc _) (hc _))
      (chain_bound M C hb w)) (pair_nonneg w)

theorem trace_moment (L : Fin r → Matrix J I ℝ) (c : Fin r → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (∑ x, (((matrixSum L x)ᵀ * matrixSum L x)^d).trace) ≤
      (Fintype.card (Fin r → Bool):ℝ) *
        (Fintype.card I * pairCost d * (∑ j, c j ^ 2)^d) := by
  apply (trace_compare L c hc hl d).trans
  exact (mul_le_mul_of_nonneg_left (scalar_moment c d) (by positivity)).trans_eq (by ring)

end LogRank.Halo
