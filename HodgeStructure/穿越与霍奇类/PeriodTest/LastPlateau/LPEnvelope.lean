import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LastPlateau

theorem cubic (x z δ L : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hd' : δ ≤ L^2) :
    6*(2*x+z)*δ - 2*x^3 - 3*x^2*z - z^3 ≤ 12*L*δ := by
  let u := 2*x+z
  have hu : 0 ≤ u := by unfold u; linarith
  have h₁ : 2*u^3 ≤ 9*(2*x^3+3*x^2*z+z^3) := by
    unfold u
    linarith only [mul_nonneg (sq_nonneg (x-z)) (show 0 ≤ 2*x+7*z by linarith)]
  have h₂ : 54*u*δ - 2*u^3 ≤ 108*L*δ := by
    rcases le_total u (2*L) with h | h
    · linarith only [mul_le_mul_of_nonneg_right h hd, pow_nonneg hu 3]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd'),
        mul_nonneg (sq_nonneg (u-3*L)) (show 0 ≤ u+6*L by linarith)]
  change 6*u*δ - 2*x^3 - 3*x^2*z - z^3 ≤ 12*L*δ
  linarith only [h₁,h₂]

theorem high_start (δ L M m z c T : ℝ) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (hL : 0 ≤ L) (hd : 0 ≤ δ) (hd' : δ ≤ L^2)
    (hd₀ : m ≤ δ) (hc : m*(m+1) + 2*c ≤ 2*δ) (ht : z ≤ c)
    (ht' : 12*T ≤ (6*z+6)*c-z^3+z)
    (hp : 6*M ≤ 6*(m-1)*δ-m*(m+1)*(m-1)+6*T) :
    M ≤ L*δ := by
  linarith only [hp,ht',ht,hd₀,hc,sq_nonneg m,hm,
    mul_le_mul_of_nonneg_left hc hz,mul_nonneg hm hz,cubic m z δ L hm hz hL hd hd']

theorem improve (z q c T : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hc : 2*c ≤ q^2) (ht : z ≤ c)
    (ht' : 12*T ≤ (6*z+6)*c-z^3+z) :
    12*T ≤ 2*q^3+7*c := by
  linarith only [ht',ht,mul_le_mul_of_nonneg_left hc hz,
    mul_nonneg (sq_nonneg (z-q)) (show 0 ≤ z+2*q by linarith)]

theorem plateau_loss (s r δ q v : ℝ)
    (hs : 0 < s) (hq : 0 ≤ q) (hqv : q ≤ v) (hv : v ≤ s)
    (he : v^2=2*δ-s^2) (hf : q^2=2*δ-s^2-2*s*(r-s)) :
    6*r*δ-3*s*r*(r-s)-s^3+q^3 ≤ 6*s*δ-s^3+v^3 := by
  have hv' := hq.trans hqv
  have h₂ : 3*(v^4-q^4) ≤ 4*s*(v^3-q^3) := by
    have h : q^3 ≤ v^3 := pow_le_pow_left₀ hq hqv 3
    have h' : 0 ≤ v^2+2*v*q+3*q^2 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg (v-q)) h']
  have hh : 0 < 4*s := by linarith
  apply le_of_mul_le_mul_left _ hh
  linarith only [h₂, congrArg (fun a : ℝ ↦ a^2) he, congrArg (fun a : ℝ ↦ a^2) hf]

theorem wide (δ L M s r z c T : ℝ) (hs : 0 < s) (hz : 0 ≤ z)
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hd' : δ ≤ L^2) (hr : s ≤ r) (hw : L ≤ s)
    (hc : 2*s*(r+1)-s*(s-1)+2*c ≤ 2*δ) (ht : z ≤ c)
    (ht' : 12*T ≤ (6*z+6)*c-z^3+z)
    (hp : 6*M ≤ 6*r*δ-3*s*r*(r-s+2)-s*(s-1)*(s-2)+6*T) :
    M ≤ L*δ := by
  let q := Real.sqrt (2*δ-s^2-2*s*(r-s))
  let v := Real.sqrt (2*δ-s^2)
  have hr' := mul_nonneg hs.le (sub_nonneg.mpr hr)
  have hq := Real.sqrt_nonneg (2*δ-s^2-2*s*(r-s))
  have hv := Real.sqrt_nonneg (2*δ-s^2)
  have hf : q^2=2*δ-s^2-2*s*(r-s) := Real.sq_sqrt (by linarith)
  have he : v^2=2*δ-s^2 := Real.sq_sqrt (by linarith)
  have hv' : v ≤ s := by nlinarith [show 0 ≤ v from hv]
  have hqv : q ≤ v := by nlinarith [show 0 ≤ v from hv]
  have h₁ := improve z q c T hz hq (by linarith) ht ht'
  have h₂ := plateau_loss s r δ q v hs hq hqv hv' he hf
  have h₃ : 12*s*δ-2*s^3+2*v^3 ≤ 12*L*δ := by
    have h := congrArg (fun a : ℝ ↦ a*v) he
    linarith only [h,cubic s v δ L hs.le hv hL hd hd']
  linarith only [hp,h₁,h₂,h₃,hc,hs,hd',hr',sq_nonneg s,pow_le_pow_left₀ hL hw 2]

theorem sharp_tail (s z c T : ℝ) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hsz : z+1 ≤ s) (ht' : 12*T ≤ (6*z+6)*c-z^3+z) :
    24*s*T ≤ 12*s*c+12*c^2+s^2*(s^2-1) := by
  have h : 0 ≤ (s-z)^2-1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left ht' hs,
    sq_nonneg (2*c-s*z),mul_nonneg (mul_nonneg hs (show 0 ≤ s+2*z by linarith)) h]

theorem sharp (δ M s r z c T : ℝ) (hs : 0 < s) (hz : 0 ≤ z)
    (hsz : z+1 ≤ s) (hc : 2*s*(r+1)-s*(s-1)+2*c ≤ 2*δ) (ht : z ≤ c)
    (ht' : 12*T ≤ (6*z+6)*c-z^3+z)
    (hp : 6*M ≤ 6*r*δ-3*s*r*(r-s+2)-s*(s-1)*(s-2)+6*T) :
    2*s*M ≤ δ^2+s*(s-2)*δ := by
  let e := 2*δ-(2*s*(r+1)-s*(s-1)+2*c)
  have he : 0 ≤ e := sub_nonneg.mpr hc
  have he' := mul_nonneg he (show 0 ≤ e+2*s+4*c by linarith)
  unfold e at he'
  linarith only [mul_le_mul_of_nonneg_left hp hs.le,sharp_tail s z c T hs.le hz hsz ht',he']

end LastPlateau