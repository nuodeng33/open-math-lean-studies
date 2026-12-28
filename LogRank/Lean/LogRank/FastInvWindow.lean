module

public import LogRank.FastInvEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k s N : ℕ} {f v : Coef Z d}
    {η t : ℝ} {H P : Op Z d}

theorem read_price (hd : 1 ≤ d) (hs : s ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hh : Probe v t H) (ht : 1 ≤ t) (he : 0 < η) (hb : t * η ≤ 16)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    en (read H (concat f f) s) ≤ radix d ^ (12*d) * (t*η) := by
  have hu := radix_pos d
  have ht0 := zero_le_one.trans ht
  have hs0 := mul_nonneg ht0 he.le
  let x := read H (concat f f) s
  let y := read (P*H) (concat f f) s
  let a := radix d ^ (3*d+1) * (η^2*t^2)
  have hx : en (x-y) ≤ a := by
    apply (read_sensitivity hh.short (projected_short hp hh.short) (by positivity)
      (hh.projected_cost hr) (concat f f) s).trans
    have hq := (pow_le_pow_left₀ (by norm_num) (radix_four hd) s).trans
      (pow_le_pow_right₀ (radix_ge d) hs)
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hq (by positivity))
      (read_square_budget hs hf) (en_nn _) (by positivity)).trans_eq
    unfold a
    rw [mul_right_comm,← pow_add,show d+(2*d+1) = 3*d+1 by omega]
  have hy : en y ≤ a := by
    have hm : 1+Angle.mass H ≤ t^2*((d:ℝ)+2) := by
      linarith only [hh.mass hv,one_le_pow₀ (n := 2) ht]
    apply (hw.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans
    unfold a
    rw [← mul_assoc,mul_comm _ ((d:ℝ)+2)]
    have hg : (d:ℝ)+2 ≤ radix d := by unfold radix; linarith [Nat.cast_nonneg (α := ℝ) d]
    exact mul_le_mul_of_nonneg_right (hg.trans (le_self_pow₀ (radix_ge d) (by omega)))
      (by positivity)
  have hx' : en x ≤ 4*a := by
    have hu' : en x ≤ 2*(en (x-y)+en y) := by simpa using en_add (x-y) y
    linarith only [hx,hy,hu']
  apply hx'.trans
  have hg : 64 * radix d ^ (3*d+1) ≤ radix d ^ (12*d) := by
    have hl : 64 ≤ radix d ^ 3 := by
      simpa only [show (4:ℝ)^3 = 64 by norm_num] using pow_le_pow_left₀ (by norm_num) (radix_four hd) 3
    apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ radix d ^ (3*d+1))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (radix_ge d) (by omega)
  have h₁ := mul_le_mul_of_nonneg_right hb hs0
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos hu (3*d+1)).le
  unfold a
  linarith only [h₂,mul_le_mul_of_nonneg_right hg hs0]

def WindowAll (f v : Coef Z d) (k N : ℕ) (η : ℝ) :=
  ∀ j ≤ N, sqMean d (output (speed d) (stage v j) f k) ≤ budget d * (amp j * η)

theorem full_window (hd : 1 ≤ d) (hk : k+k = d) (hf : en f ≤ 1)
    (hz : f (empty Z d) = 0) (hv : en v ≤ 1) (he : 0 < η)
    (hb : amp N * η ≤ 16) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    WindowAll f v k N η := by
  intro j hj
  apply output_le hk (mul_nonneg (amp_pos _).le he.le)
  intro s hs
  cases s with
  | zero =>
    rw [en_sum,Fintype.sum_unique,read_nil,concat_nil,hz,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    have h₁ := amp_pos j
    have h₂ := radix_pos d
    positivity
  | succ s =>
    exact read_price hd hs hf hv (stage_probe v j) (amp_ge j) he
      ((mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hb) hp hr
      (hw _ (by omega) hs _ (stage_probe v j).short)

end LogRank.Square.Fast
