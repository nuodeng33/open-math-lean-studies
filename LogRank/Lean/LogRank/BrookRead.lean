module

public import LogRank.BrookReadTransfer
public import LogRank.BrookReadChart

/-! Bidirectional transfer of the nonconstant tensor prices through a moving chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {x y : J → R} {z : K → R} {A B C : ℝ}

variable {M : Matrix I (I × I) ℝ} {D : I → R} {W V : I → ℝ} {r X : ℝ}

private theorem read_geom (d : ℕ) :
    (∑ j ∈ range d, (4096:ℝ)^(j+1)) ≤ 2 * 4096^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ,pow_succ (4096:ℝ) d]
    linarith only [ih,show (0:ℝ) ≤ 4096^d by positivity]

private theorem read_weight (hn : 1 ≤ n) : (16:ℝ)^n * 2 ≤ 4096^n := by
  have h : (2:ℝ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (16:ℝ)^n)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem ReadPrice.transfer (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (h : ReadPrice d (64*r) s x 16) (hX : 0 ≤ X) (L : R →ₗ[ℝ] ℝ)
    (hx : ∀ n, 1 ≤ n → n ≤ d → r^(2*n) * en (tensorRead L s n) ≤ X)
    (n : ℕ) (hn : 1 ≤ n) :
    r^(2*n) * en (tensorRead L x n) ≤ (2:ℝ)^(12*d) * X := by
  have hpow (j : ℕ) (Y : ℝ) :
      (64*r)^(2*j) * Y = 4096^j * (r^(2*j) * Y) := by
    rw [mul_pow,pow_mul (64:ℝ),mul_assoc]
    norm_num
  have hsum : (∑ j ∈ range d, (64*r)^(2*(j+1)) * en (tensorRead L s (j+1))) ≤
      2 * 4096^d * X := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (read_geom d) hX)
    rw [Finset.sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (hx (j+1) (by omega) (mem_range.mp hj)) (by positivity)
  have hu := h.iterate_pos hs hp (by norm_num) L hn
  rw [hpow] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [pow_mul (2:ℝ),show (2:ℝ)^12 = 4096 by norm_num]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4096^n)
  apply ht.trans
  rw [mul_assoc (2:ℝ),← mul_assoc ((16:ℝ)^n)]
  exact mul_le_mul_of_nonneg_right (read_weight hn) (by positivity)

theorem chart_read (hD : Deep P 1 D) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (hV : ∀ i, 1/2 ≤ V i ∧ V i ≤ 1) (hr : 1 ≤ r) (hX : 0 ≤ X)
    (L : R →ₗ[ℝ] ℝ)
    (hx : ∀ n, 1 ≤ n → n ≤ d → r^(2*n) * en (tensorRead L (tint W D) n) ≤ X)
    (n : ℕ) (hn : 1 ≤ n) (hd : n ≤ d) :
    r^(2*n) * en (tensorRead L (tint V (chart M d W D)) n) ≤ (2:ℝ)^(12*d) * X := by
  have ha : 64 ≤ 64*r := by linarith only [hr]
  have hh := chart_head_price hD hp ha hm hW hV (by omega)
  exact (hh.mono (by norm_num : (4:ℝ) ≤ 16)).transfer (hD.tint_of W) hp hX L hx n hn

theorem unchart_read (hD : Deep P 1 D) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (hV : ∀ i, 1/2 ≤ V i ∧ V i ≤ 1) (hr : 1 ≤ r) (hX : 0 ≤ X)
    (L : R →ₗ[ℝ] ℝ)
    (hx : ∀ n, 1 ≤ n → n ≤ d →
      r^(2*n) * en (tensorRead L (tint V (chart M d W D)) n) ≤ X)
    (n : ℕ) (hn : 1 ≤ n) (hd : n ≤ d) :
    r^(2*n) * en (tensorRead L (tint W D) n) ≤ (2:ℝ)^(12*d) * X := by
  have ha : 64 ≤ 64*r := by linarith only [hr]
  have hh := unchart_head_price hD hp ha hm hW hV (by omega)
  exact (hh.mono (by norm_num : (10:ℝ) ≤ 16)).transfer
    ((hD.chart_pos M d W).tint_of V) hp hX L hx n hn

end LogRank.Square.Fast.Brook
