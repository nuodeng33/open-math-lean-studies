module

public import RA18.SparseIndexSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A negative column minimum contradicts a single-exchange test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

theorem Prices.bilinear (P : Prices Q u) (a b : Fin r → ℝ) :
    (P.Xᵀ *ᵥ a) ⬝ᵥ (P.Xᵀ *ᵥ b) = ∑ i, ∑ j, a i*b j*(P.X i ⬝ᵥ P.X j) := by
  rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec,dotProduct,sum_mul]
  exact sum_congr rfl fun j _ => by
    change ((P.X i ⬝ᵥ P.X j) * b j) * a i = _
    ring

theorem Prices.obtuse_sum (P : Prices Q u) (h : Normal Q g u v)
    (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) :
    sq (P.Xᵀ *ᵥ a) ≤ ∑ i, Q.d i * (a i)^2 := by
  rw [sq_dot,P.bilinear]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i),← sq_dot,P.X_sq]
  have hn : (∑ j ∈ univ.erase i, a i*a j*(P.X i ⬝ᵥ P.X j)) ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (ha i) (ha j)) (P.negative h i j (mem_erase.mp hj).1.symm).le
  linarith only [hn]

theorem Prices.lower_column (P : Prices Q u) (h : Normal Q g u v)
    (j : Q.J) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : t < 0) (he : a = Q.Tᵀ j - t • u) :
    1-Q.e j < ∑ i, Q.d i * (a i)^2 := by
  apply lt_of_lt_of_le _ (P.obtuse_sum h a ha)
  let Y := (Q.Tᵀ * P.X) j
  let X := P.Xᵀ *ᵥ u
  have hv : P.Xᵀ *ᵥ a = (1:ℝ) • Y + (-t) • X := by
    rw [he,mulVec_sub,mulVec_smul,one_smul,neg_smul,← sub_eq_add_neg]
    have hh : P.Xᵀ *ᵥ Q.Tᵀ j = Y := by
      rw [mulVec_transpose]
      rfl
    rw [hh]
  have hp : 0 < Y ⬝ᵥ X := (P.exterior h).2.1 j
  have hh := mul_pos (neg_pos.mpr ht) hp
  have hy : sq Y = 1-Q.e j := P.TX_sq j
  rw [hv,euclid_sum,hy]
  linarith only [hh,mul_nonneg (sq_nonneg (-t)) (sq_nonnegative X)]

theorem Normal.upper_column (h : Normal Q g u v)
    {i : Fin r} (hi : 0 < u i) (j : Q.J) {l : Q.J} (hne : j ≠ l)
    (hw : Wins Q.A Q.w (insert l.val (Q.I.erase (Q.lead i).val)))
    (a : Fin r → ℝ) (ha : a i = 0) {t : ℝ} (he : a = Q.Tᵀ j - t • u) :
    ∑ k, Q.d k * (a k)^2 ≤ 1-Q.e j := by
  let y := fun k => Q.d k * a k
  let b := -(u ⬝ᵥ y) / u i
  let x : Fin r → ℝ := y + Pi.single i b
  have hu : u ⬝ᵥ x = 0 := by
    rw [show x = _ from rfl,dotProduct_add,dotProduct_single]
    unfold b
    field_simp
    ring
  have hx (k) (hk : k ≠ i) : x k = Q.d k * a k := by simp [x,y,hk]
  have hl := h.other_bound hne hw ha hx hu
  let c := ∑ k, Q.d k*(a k)^2
  have hc : c = Real.sqrt (1-Q.e j) * (Q.A *ᵥ x) j.val := by
    rw [← Q.outside_eval]
    have hb : a ⬝ᵥ x = (Q.Tᵀ *ᵥ x) j := by
      rw [he,sub_dotProduct,smul_dotProduct,hu,smul_zero,sub_zero]
      rfl
    rw [← hb]
    exact sum_congr rfl fun k _ => by
      by_cases hh : k = i
      · rw [hh,ha];ring
      rw [hx k hh];ring
  have hp := sub_pos.mpr (Q.e_lt j)
  by_contra! hn
  have hz : 0 < c := hp.trans hn
  have ht : c * c ≤ (1-Q.e j) * c := by
    conv_lhs => rw [← pow_two,hc,mul_pow,Real.sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left hl hp.le
  exact hn.not_ge (le_of_mul_le_mul_right ht hz)

end RA18.Weight.Index
