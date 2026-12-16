import ParitySingleSameBridge
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Real spectral separation for the actual ordered frozen two-mask
normal form. A sign at the midpoint between the uncoupled values q²
and 1 yields all three real roots, not just an isolated expanding root. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Matrix Set Filter
open scoped Matrix Topology
set_option maxRecDepth 4096

def pencil (q x y z t : ℝ) : ℝ := (alternatingJac3 q x y z - t • 1).det

theorem pencil_zero (q x y z : ℝ) :
    pencil q x y z 0 = (q+x^2)*(q+y^2+z^2) := by
  simp [pencil,alternatingJac3,det_fin_three]
  ring

theorem pencil_one (q x y z : ℝ) :
    pencil q x y z 1 = x^2*z^2 := by
  simp [pencil,alternatingJac3,det_fin_three]
  ring

theorem pencil_mid_formula (q x y z : ℝ) :
    let w := (1-q^2)/2
    pencil q x y z (1-w) =
      -w^3 + w*(x*y)^2 - w*(x*y)*(1+q^2) + w*q*(x^2+y^2+z^2) + x^2*z^2 := by
  simp [pencil,alternatingJac3,det_fin_three]
  ring

theorem pencil_mid_neg {q x y z : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hx : |x| ≤ (1-q^2)/6) (hy : |y| ≤ (1-q^2)/6) (hz : |z| ≤ (1-q^2)/6) :
    pencil q x y z ((1+q^2)/2) < 0 := by
  let w := (1-q^2)/2
  have hq2 : q^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hq') (by linarith : 0 < 1+q)]
  have hw : 0 < w := by unfold w;linarith
  have hw' : w ≤ 1 := by unfold w;nlinarith only [sq_nonneg q]
  have hw2 : w^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hw') (by positivity : 0 ≤ 1+w)]
  have hx' : |x| ≤ w/3 := by unfold w;linarith
  have hy' : |y| ≤ w/3 := by unfold w;linarith
  have hz' : |z| ≤ w/3 := by unfold w;linarith
  have bound (a : ℝ) (h : |a| ≤ w/3) : a^2 ≤ w^2/9 := by
    have hh := pow_le_pow_left₀ (abs_nonneg a) h 2
    rw [sq_abs] at hh
    linarith only [hh]
  have hxy : |x*y| ≤ w^2/9 := by
    rw [abs_mul]
    nlinarith only [mul_le_mul hx' hy' (abs_nonneg _) (show 0≤w/3 by positivity)]
  have hQ : |x*y| *(1+q^2) ≤ 2*(w^2/9) :=
    (mul_le_mul hxy (show 1+q^2 ≤ 2 by linarith) (by positivity) (by positivity)).trans_eq (mul_comm ..)
  have hQ' : - w*(x*y)*(1+q^2) ≤ 2*(w^3/9) := by
    have h := mul_le_mul_of_nonneg_right (neg_le_abs (x*y)) (show 0≤1+q^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left (h.trans hQ) hw.le]
  have hX : (x*y)^2 ≤ w^4/81 := by
    have h := pow_le_pow_left₀ (abs_nonneg (x*y)) hxy 2
    rw [sq_abs] at h
    linarith only [h]
  have hX' : w*(x*y)^2 ≤ w^3/81 := by
    have h := mul_le_mul_of_nonneg_left hX hw.le
    have hh := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ w^3/81)
    linarith only [h,hh]
  have hY : w*q*(x^2+y^2+z^2) ≤ w^3/3 := by
    have ht : x^2+y^2+z^2 ≤ w^2/3 := by linarith only [bound x hx',bound y hy',bound z hz']
    have hf := mul_le_mul hq'.le ht (by positivity : 0≤x^2+y^2+z^2) zero_le_one
    linarith only [mul_le_mul_of_nonneg_left hf hw.le]
  have hZ : x^2*z^2 ≤ w^3/81 := by
    have hf := mul_le_mul (bound x hx') (bound z hz') (sq_nonneg _) (by positivity : 0 ≤ w^2/9)
    linarith only [hf,mul_le_mul_of_nonneg_left hw' (by positivity : 0≤w^3/81)]
  have hF := pencil_mid_formula q x y z
  change pencil q x y z (1-w) =
    -w^3 + w*(x*y)^2 - w*(x*y)*(1+q^2) + w*q*(x^2+y^2+z^2) + x^2*z^2 at hF
  rw [show (1+q^2)/2 = 1-w from by unfold w;ring,hF]
  linarith only [hQ',hX',hY,hZ,pow_pos hw 3]

private theorem zero_strict_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : 0 < f a) (hb : f b < 0) : ∃ t ∈ Ioo a b, f t = 0 := by
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun h => ha.ne' (h.symm ▸ ht')),
    lt_of_le_of_ne ht.2 (fun h => hb.ne (h ▸ ht'))⟩,ht'⟩

theorem exact_three_real_roots {q x y z : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hx : |x| ≤ (1-q^2)/6) (hy : |y| ≤ (1-q^2)/6) (hz : |z| ≤ (1-q^2)/6) :
    ∃ l m r : ℝ, 0 < l ∧ l < m ∧ m < 1 ∧ 1 < r ∧
      pencil q x y z l = 0 ∧ pencil q x y z m = 0 ∧ pencil q x y z r = 0 := by
  let c := (1+q^2)/2
  have hc0 : 0 < c := by unfold c;positivity
  have hc1 : c < 1 := by unfold c;nlinarith only [mul_pos (sub_pos.mpr hq') (by linarith : 0 < 1+q)]
  have hp0 : 0 < pencil q x y z 0 := by rw [pencil_zero];positivity
  have hp1 : 0 < pencil q x y z 1 := by rw [pencil_one];positivity
  have hpc : pencil q x y z c < 0 := pencil_mid_neg hq hq' hx hy hz
  have hcont : Continuous (pencil q x y z) := by
    unfold pencil
    simp only [det_fin_three,alternatingJac3]
    fun_prop
  obtain ⟨l,hl,hl0⟩ := zero_strict_between hcont hc0 hp0 hpc
  obtain ⟨m,hm,hm0⟩ := zero_strict_between hcont.neg hc1 (neg_pos.mpr hpc) (neg_neg_of_pos hp1)
  obtain ⟨r,hr,hr0⟩ := alternatingJac3_root q x y z hx0 hz0
  exact ⟨l,m,r,hl.1,hl.2.trans hm.1,hm.2,hr,hl0,neg_eq_zero.mp hm0,hr0⟩

#print axioms pencil_mid_neg
#print axioms exact_three_real_roots
end MAIS.CoinLine.Parity.SingleTail
