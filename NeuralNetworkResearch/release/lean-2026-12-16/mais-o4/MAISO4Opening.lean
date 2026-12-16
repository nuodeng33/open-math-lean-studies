import MAISO4Localization

/-! # Planar opening estimate in Gram coordinates
No angle chart, orientation convention, or angular Taylor series is required. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

theorem transverse (W : W3) (i j k : Fin 3) :
    let a := G W i i
    let b := G W j j
    let c := G W k k
    let g := G W i j
    let t := G W i k
    let s := G W j k
    (c*(a+b+2*g)-(t+s)^2)*(c*(a+b-2*g)-(t-s)^2) = (c*(a-b)-(t^2-s^2))^2 := by
  intro a b c g t s
  have hd : a*b*c+2*g*s*t = a*s^2+b*t^2+c*g^2 := G_det _ _ _ _
  linear_combination 4*c*hd

theorem transverse_bound {a b c g t s : ℝ} (d : ℝ)
    (ha : 99/100 ≤ a) (hb : 99/100 ≤ b) (hc : 99/100 ≤ c) (hc' : c ≤ 101/100)
    (hg : g ≤ -99/100) (ht : |t| ≤ 1/100) (hs : |s| ≤ 1/100)
    (hp : 0 ≤ a+b+2*g)
    (he : (c*(a+b+2*g)-(t+s)^2)*(c*(a+b-2*g)-(t-s)^2) =
      (c*(a-b)-(t^2-s^2))^2) :
    a+b+2*g ≤ (11/5)*(t^2+s^2) + 4*((a-d)^2+(b-d)^2) := by
  have ht' : t^2 ≤ 1/10000 := by nlinarith [sq_abs t,abs_nonneg t]
  have hs' : s^2 ≤ 1/10000 := by nlinarith [sq_abs s,abs_nonneg s]
  have hT : c*(a+b-2*g)-(t-s)^2 ≥ 3 := by
    have hr : 39/10 ≤ a+b-2*g := by linarith
    linarith only [ht',hs',sq_nonneg (t+s),mul_le_mul hc hr (by norm_num) (by linarith : 0 ≤ c)]
  have hv : 0 ≤ c*(a+b+2*g)-(t+s)^2 := by
    by_contra! h
    have hlt := mul_neg_of_neg_of_pos h (by linarith : 0 < c*(a+b-2*g)-(t-s)^2)
    rw [he] at hlt
    exact (sq_nonneg _).not_gt hlt
  have hl : 3*(c*(a+b+2*g)-(t+s)^2) ≤ (c*(a-b)-(t^2-s^2))^2 := by
    rw [←he,mul_comm]
    exact mul_le_mul_of_nonneg_left hT hv
  have h₁ : (c*(a-b))^2 ≤ 4*((a-d)^2+(b-d)^2) := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (by nlinarith : c^2 ≤ 2) (sq_nonneg (a-b)),
      sq_nonneg (a+b-2*d)]
  have h₂ : (t^2-s^2)^2 ≤ (t^2+s^2)/100 := by
    linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg t),
      mul_le_mul_of_nonneg_right hs' (sq_nonneg s),mul_nonneg (sq_nonneg t) (sq_nonneg s),
      sq_nonneg t,sq_nonneg s]
  linarith only [hl,h₁,h₂,mul_le_mul_of_nonneg_right hc hp,
    sq_nonneg (c*(a-b)+(t^2-s^2)),sq_nonneg (t-s),sq_nonneg t,sq_nonneg s,
    sq_nonneg (a-d),sq_nonneg (b-d)]

theorem opening_square (a b d g : ℝ) :
    (g+d)^2 ≤ (a+b+2*g)^2+(a-d)^2+(b-d)^2 := by
  linarith only [sq_nonneg (a+b+2*g+a-d),sq_nonneg (a+b+2*g+b-d),
    sq_nonneg (a-b),sq_nonneg (g+d)]

#print axioms transverse
#print axioms transverse_bound

end
end MAIS.O4.Endpoint
