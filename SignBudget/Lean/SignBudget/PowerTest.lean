module

public import SignBudget.Locate

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

open Polynomial Matrix SignType Set

def query (p q : ℝ[X]) : ℤ :=
  sturmSignVariations p (derivative p * q) (fun s => sign ((-1)^s.natDegree*s.leadingCoeff)) -
  sturmSignVariations p (derivative p * q) (sign ∘ leadingCoeff)

/-- The two signed sums cancel at negative and zero values of q.
Only the sign at a distinct real root matters. -/
theorem query_positive {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X]) :
    0 < query p q + query p (q^2) ↔ ∃ x : ℝ, p.eval x = 0 ∧ 0 < q.eval x := by
  have id (x : ℝ) : (↑(sign x) : ℤ) + (↑(sign (x^2)) : ℤ) =
      if 0 < x then 2 else 0 := by
    rcases lt_trichotomy x 0 with h|h|h
    · simp [sign_neg h,sign_pos (sq_pos_of_ne_zero h.ne),h.not_gt]
    · simp [h]
    · simp [sign_pos h,sign_pos (sq_pos_of_ne_zero h.ne'),h]
  unfold query
  rw [← tarskiQueryOn_univ_eq_sturmSignVariations_sub,← tarskiQueryOn_univ_eq_sturmSignVariations_sub]
  simp only [tarskiQueryOn,Set.mem_univ,Finset.filter_true,← Finset.sum_add_distrib,eval_pow,id]
  rw [Finset.sum_pos_iff_of_nonneg (by intro x _; split <;> norm_num)]
  have pos (z : ℝ) : 0 < (if 0 < z then (2:ℤ) else 0) ↔ 0 < z := by split <;> simp_all
  simp [mem_roots hp,IsRoot.def,pos]

section MatrixTest
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ[X]) (e : ι → ℝ)

/-- A cutoff in the coefficient field. Here y represents a power of the
threshold. Only integer powers enter. -/
def poweredPoly (k : ℕ) (y : ℝ) : ℝ[X] :=
  (krylov A (C ∘ e)).det * (A^k).charpoly.eval (X^k * C y)

def poweredCut (k : ℕ) (y : ℝ) : ℝ := 1 + ((poweredPoly A e k y).cauchyBound : ℝ)

theorem poweredCut_pos (k : ℕ) (y : ℝ) : 0 < poweredCut A e k y := by
  unfold poweredCut
  positivity

theorem poweredPoly_eval (k : ℕ) (y s : ℝ) :
    (poweredPoly A e k y).eval s =
    (krylov (A.map (eval s)) e).det * ((A.map (eval s))^k).charpoly.eval (s^k*y) := by
  have hk : (krylov A (C ∘ e)).det.eval s = (krylov (A.map (eval s)) e).det := by
    change (Polynomial.evalRingHom s) _ = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply,map_krylov]
    have he : ((Polynomial.evalRingHom s) ∘ (C ∘ e)) = e := by
      funext i
      exact eval_C
    rw [he]
    rfl
  rw [poweredPoly,eval_mul,hk]
  have hh := eval_map_apply (p := (A^k).charpoly) (Polynomial.evalRingHom s) (X^k*C y)
  have he : ⇑(Polynomial.evalRingHom s) = eval s := rfl
  rw [he,eval_mul,eval_pow,eval_X,eval_C] at hh
  rw [← he,← Matrix.map_pow, charpoly_map,he,hh]

variable {A e} {k : ℕ} {y s : ℝ}

theorem powered_safe (hA : (A.map (eval 0)).det ≠ 0)
    (hK : (krylov (A.map (eval 0)) e).det ≠ 0) (hk : 0 < k)
    (hs : poweredCut A e k y ≤ s) :
    (krylov (A.map (eval s)) e).det ≠ 0 ∧
      ((A.map (eval s))^k).charpoly.eval (s^k*y) ≠ 0 := by
  have hn : poweredPoly A e k y ≠ 0 := by
    have h : (poweredPoly A e k y).eval 0 ≠ 0 := by
      rw [poweredPoly_eval,zero_pow hk.ne',zero_mul]
      apply mul_ne_zero hK
      rw [eval_charpoly,map_zero,zero_sub,Matrix.det_neg,Matrix.det_pow]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hA)
    exact fun hz => h (by rw [hz,eval_zero])
  have ht : (poweredPoly A e k y).eval s ≠ 0 := by
    intro h
    have hlt := NNReal.coe_lt_coe.mpr (Polynomial.IsRoot.norm_lt_cauchyBound hn (a := s) h)
    rw [coe_nnNorm,Real.norm_eq_abs] at hlt
    rw [poweredCut] at hs
    linarith [le_abs_self s]
  rw [poweredPoly_eval] at ht
  exact ⟨left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩

theorem root_power {B : Matrix ι ι ℝ} {x : ℝ} (h : B.charpoly.eval x = 0) (k : ℕ) :
    (B^k).charpoly.eval (x^k) = 0 := by
  obtain ⟨v,hv,he⟩ := char_iff.mp h
  refine char_iff.mpr ⟨v,hv,?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,←vecMul_vecMul,ih,smul_vecMul,he,smul_smul,pow_succ]

end MatrixTest

variable {r : ℕ} {F : Form r}

/-- Compare a candidate stored as its k-th power without extracting a radical. -/
def comparePower (F : Form r) (k : ℕ) (y : ℝ) : Bool :=
  let s := poweredCut (pencil F) (startVec F) k y
  let P := ((pencil F).map (eval s)).charpoly
  let Q := C (s^k*y) - X^k
  decide (0 < query P Q + query P (Q^2))

theorem comparePower_iff (hr : 0 < r) (hF : ∀ z, 0 ≤ MvPolynomial.eval z F)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    comparePower F k (t^k) = true ↔ infVal F < t := by
  let d := boxSize F
  have hd : Odd d := box_odd F
  let s := poweredCut (pencil F) (startVec F) k (t^k)
  have hs : 0 < s := poweredCut_pos _ _ _ _
  have hA := pencil_nonsingular hr F
  have hK := pencil_cyclic F
  let P := ((pencil F).map (eval s)).charpoly
  let Q : ℝ[X] := C (s^k * t^k) - X^k
  have hP : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  change decide (0 < query P Q + query P (Q^2)) = true ↔ _
  rw [decide_eq_true_eq,query_positive hP]
  have qx (x : ℝ) : 0 < Q.eval x ↔ x^k < (s*t)^k := by
    rw [mul_pow]
    simp [Q,sub_pos]
  constructor
  · rintro ⟨x,hx,hq⟩
    obtain ⟨z,_,hz⟩ := pencil_real (powered_safe hA hK hk (y := t^k) le_rfl).1 hx
    have hzx : minObjective d F s ≤ x := hz ▸ minObjective_le hd hF hs z
    have hx0 := (minObjective_nonneg hd hF hs).trans hzx
    have hxt := (pow_lt_pow_iff_left₀ hx0 (mul_pos hs ht).le hk.ne').mp ((qx x).mp hq)
    apply lt_of_le_of_lt (infVal_le_minObjective_div hd hF hs)
    rw [div_lt_iff₀ hs,mul_comm]
    exact hzx.trans_lt hxt
  · intro h
    have hst : minObjective d F s / s < t := by
      by_contra! bad
      obtain ⟨B,hB,z,hz,he,_⟩ := exists_stationary_crossing hd hF hs h bad
      have hy := root_power (pencil_value hz) k
      rw [he,mul_pow] at hy
      exact (powered_safe hA hK hk hB).2 hy
    obtain ⟨z,hz,he⟩ := exists_stationary_value hd hF hs
    rw [div_lt_iff₀ hs,mul_comm] at hst
    refine ⟨minObjective d F s,he ▸ pencil_value hz,(qx _).mpr ?_⟩
    exact (pow_lt_pow_iff_left₀ (minObjective_nonneg hd hF hs) (mul_pos hs ht).le hk.ne').mpr hst

end SignBudget.Pencil
