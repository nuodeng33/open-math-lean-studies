module

public import LogRank.DoubleMarkRead
public import LogRank.DoubleWeight

/-! The measured and unmeasured estimates overlap at tη = 1. This gives
a price for every stage without an upper cutoff on the window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}

private theorem price (hd : 1 ≤ d) (hs : s ≤ d) :
    4*(4:ℝ)^s*((d:ℝ)+2) ≤ 2^(12*d) := by
  have hb : (d:ℝ)+2 ≤ 2^(d+1) := by
    exact_mod_cast (show d+2 ≤ 2^(d+1) from Nat.lt_two_pow_self)
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4*4^s)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem read_price (hd : 1 ≤ d) (hs : s ≤ d) (hf : en (dilate ((d:ℝ)^3) f) ≤ 1)
    (hv : en v ≤ 1) (hh : Probe v t H) (ht : 1 ≤ t) (he : 0 < η)
    (hp : Moment.Contractive P) (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ((d:ℝ)^2)^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    ((d:ℝ)^2)^(2*s)*en (read H (concat f f) s) ≤ (2:ℝ)^(12*d)*(t*η) := by
  have ht₀ := zero_lt_one.trans_le ht
  have h₄ : (1:ℝ) ≤ 4^s := one_le_pow₀ (by norm_num)
  have hg := price hd hs
  rcases le_total 1 (t*η) with h|h
  · apply (raw hd hs hf hh).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h)
    apply le_trans _ hg
    exact (show (d:ℝ)+1 ≤ d+2 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [h₄]))
  let x := read H (concat f f) s
  let y := read (P*H) (concat f f) s
  let u := ((d:ℝ)^2)^(2*s)
  let M := (4:ℝ)^s*((d:ℝ)+2)
  have hx : u * en (x-y) ≤ M * (t*η)^2 := by
    apply (perturb hd hs hf hh hp hp₀ hr).trans
    apply (mul_le_mul_of_nonneg_left (show (d:ℝ)+1 ≤ d+2 by linarith)
      (by positivity : 0 ≤ 4^s * (η^2*t^2))).trans_eq
    unfold M
    ring
  have hy : u * en y ≤ M * (t*η)^2 := by
    have hm : 1+Angle.mass H ≤ t^2*((d:ℝ)+2) := by
      linarith only [hh.mass hv,one_le_pow₀ (n := 2) ht]
    apply (hw.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans
    rw [show η^2*(t^2*((d:ℝ)+2)) = ((d:ℝ)+2)*(t*η)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h₄) (sq_nonneg _)
  have he₁ : en x ≤ 2*(en (x-y)+en y) := by simpa using en_add (x-y) y
  have hu : 0 ≤ u := by unfold u; positivity
  have hq : u * en x ≤ 4*M*(t*η)^2 := by
    linarith only [mul_le_mul_of_nonneg_left he₁ hu,hx,hy]
  rw [mul_assoc 4] at hg
  exact hq.trans (mul_le_mul hg (by rw [sq]; exact mul_le_of_le_one_left (by positivity) h)
    (sq_nonneg _) (by positivity))

theorem output_price (hd : 1 ≤ d) (hk : k+k=d)
    (hf : en (dilate ((d:ℝ)^3) f) ≤ 1) (hz : f (empty Z d) = 0)
    (hv : en v ≤ 1) (he : 0 < η) (hp : Moment.Contractive P)
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      ((d:ℝ)^2)^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) (j : ℕ) :
    sqMean d (output (rate d) (stage v j) f k) ≤ allowance d * (amp j * η) := by
  apply output_le hd hk (mul_nonneg (amp_pos _).le he.le)
  intro s hs
  cases s with
  | zero =>
    rw [en_sum,Fintype.sum_unique,read_nil,concat_nil,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),
      mul_zero]
    have h₁ := amp_pos j
    positivity
  | succ s =>
    exact read_price hd hs hf hv (stage_probe v j) (amp_ge j) he hp hp₀ hr
      (hw _ (by omega) hs _ (stage_probe v j).short)

end LogRank.Square.Fast.DoubleMark
