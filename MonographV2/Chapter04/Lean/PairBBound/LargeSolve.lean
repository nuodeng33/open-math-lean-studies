module

public import PairBBound.Large

/-! PAIR-CHARTS. The bounded-multiplier reciprocal branch requires one linear solve after setting the first entry. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}

variable {M B u : ℝ}

lemma norm_rhs (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1) (h : |z-ℓ*P.third X Z z| ≤ δ)
    (hu : |u| ≤ 2*δ) (hm : |P.k+2*P.w*Z| ≤ M) :
    |P.rhs X Z z t ℓ u| ≤ (1+2*M)*δ := by
  have hv : |ℓ*(P.k+2*P.w*Z)*t| ≤ M := by
    rw [abs_mul,abs_mul]
    have ha := (mul_le_mul hℓ hm (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul ha (by linarith : |t| ≤ 1) (abs_nonneg _)
      ((abs_nonneg _).trans hm)).trans_eq (mul_one _)
  unfold rhs
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_mul]
  nlinarith only [h,mul_le_mul hv hu (abs_nonneg _) ((abs_nonneg _).trans hm)]

lemma estimate {a b c d e : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 1) (hc : |c| ≤ δ)
    (hd : |d| ≤ (1+2*M)*δ) (he : 1/4 ≤ e) :
    |(a*c+b*d)/e| ≤ (12+8*M)*δ := by
  have hp : 0 < e := by linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hs : 0 ≤ (12+8*M)*δ := by nlinarith only [(abs_nonneg _).trans hc,(abs_nonneg _).trans hd]
  nlinarith only [mul_le_mul ha hc (abs_nonneg _) (by norm_num),
    mul_le_mul hb hd (abs_nonneg _) zero_le_one,mul_le_mul_of_nonneg_left he hs]

lemma estimate' {a b c d e : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 1) (hc : |c| ≤ δ)
    (hd : |d| ≤ (1+2*M)*δ) (he : 1/4 ≤ e) :
    |(a*d+b*c)/e| ≤ (12+16*M)*δ := by
  have hp : 0 < e := by linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hs : 0 ≤ (12+16*M)*δ := by nlinarith only [(abs_nonneg _).trans hc,(abs_nonneg _).trans hd]
  nlinarith only [mul_le_mul ha hd (abs_nonneg _) (by norm_num),
    mul_le_mul hb hc (abs_nonneg _) zero_le_one,mul_le_mul_of_nonneg_left he hs]

theorem close_large (hw : |P.w| ≤ 2) (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1) (hh : P.h = 0)
    (hj : |P.j| ≤ 1) (hl : |P.l| ≤ 1/4)
    (h : |x-ℓ*P.first X| ≤ δ) (g : |y-ℓ*P.second X Z z| ≤ δ)
    (k : |z-ℓ*P.third X Z z| ≤ δ) (hs : δ ≤ 1)
    (hm : |P.k+2*P.w*Z| ≤ M) (hn : |P.m+2*P.w*X| ≤ M) (hb : (M+8)*|t| ≤ 1/8) :
    ∃ u v r : ℝ, |u| ≤ 2*δ ∧ |v| ≤ (12+8*M)*δ ∧ |r| ≤ (12+16*M)*δ ∧
      x+u = ℓ*P.first (X+t*u) ∧
      y+v = ℓ*P.second (X+t*u) (Z+t*v) (z+r) ∧ z+r = ℓ*P.third (X+t*u) (Z+t*v) (z+r) := by
  let dx := P.dx X x t ℓ
  let b := P.m+2*P.w*(X+t*dx)
  have hbt : |b| * |t| ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (P.bound_B hw ht hℓ h hs hn) (abs_nonneg _)).trans hb
  have he := P.det_bound hw ht hℓ hj hl hbt
  obtain ⟨hn₀,hn₁⟩ := P.denom_bounds hw ht hℓ
  have hu := P.dx_bound hw ht hℓ h
  have hd := P.norm_rhs ht hℓ k hu hm
  have hc : |-(y-ℓ*P.second X Z z)| ≤ δ := by rwa [abs_neg]
  have ha : |1-ℓ*P.l| ≤ 2 := by
    refine (abs_sub ..).trans ?_
    rw [abs_one]
    linarith only [small_prod hℓ (show |P.l| ≤ 1 by linarith)]
  have hv : |ℓ*b*t| ≤ 1 := by
    rw [mul_assoc,abs_mul,abs_mul]
    exact (mul_le_mul hℓ (by linarith : |b| * |t| ≤ 1) (by positivity) zero_le_one).trans_eq (one_mul _)
  refine ⟨dx,P.dy X Z y z t ℓ dx b,P.dz X Z y z t ℓ dx b,hu,
    estimate ha (small_prod hℓ hj) hc hd he,
    estimate' (show |P.denominator t ℓ| ≤ 2 by rw [abs_of_pos (by linarith)];exact hn₁)
      hv hc hd he,P.dx_correct (by linarith) _ _,?_⟩
  exact P.yz_correct hh (show P.det t ℓ b ≠ 0 by linarith) X Z y z dx rfl

end Mixed

end
end MultiplicationBudget.PairBBound
