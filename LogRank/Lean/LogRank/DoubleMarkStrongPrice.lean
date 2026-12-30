module

public import LogRank.DoubleMarkInverse

/-! Each order has both an unfiltered bound and a quadratic measurement
bound. They can be combined against any intermediate energy budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

private theorem price (hd : 1 ≤ d) (hs : s ≤ d) :
    4*(4:ℝ)^s*((d:ℝ)+2) ≤ 2^(12*d) := by
  have hb : (d:ℝ)+2 ≤ 2^(d+1) := by
    exact_mod_cast (show d+2 ≤ 2^(d+1) from Nat.lt_two_pow_self)
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4*4^s)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem read_price (hd : 1 ≤ d) (hs : s ≤ d) (hf : en (dilate ((d:ℝ)^3) f) ≤ 1)
    (hv : en v ≤ 1) (hh : Probe v t H) (ht : 1 ≤ t) (h : 1 ≤ X ∨ (t*η)^2 ≤ X)
    (hp : Moment.Contractive P) (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ((d:ℝ)^2)^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    ((d:ℝ)^2)^(2*s)*en (read H (concat f f) s) ≤ (2:ℝ)^(12*d)*X := by
  have ht₀ := zero_lt_one.trans_le ht
  have h₄ : (1:ℝ) ≤ 4^s := one_le_pow₀ (by norm_num)
  have hg := price hd hs
  rcases h with h|h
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
  exact hq.trans (mul_le_mul hg h
    (sq_nonneg _) (by positivity))

theorem output_price (hd : 1 ≤ d) (hk : k+k=d)
    (hf : en (dilate ((d:ℝ)^3) f) ≤ 1) (hz : f (empty Z d) = 0)
    (hv : en v ≤ 1) (hp : Moment.Contractive P)
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      ((d:ℝ)^2)^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) (j : ℕ)
    (hx : 1 ≤ X ∨ (amp j * η)^2 ≤ X) :
    sqMean d (output (rate d) (stage v j) f k) ≤ allowance d * X := by
  have hX : 0 ≤ X := hx.elim (zero_le_one.trans ·) ((sq_nonneg _).trans ·)
  apply output_le hd hk hX
  intro s hs
  cases s with
  | zero =>
    rw [en_sum,Fintype.sum_unique,read_nil,concat_nil,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),
      mul_zero]
    positivity
  | succ s =>
    exact read_price hd hs hf hv (stage_probe v j) (amp_ge j) hx hp hp₀ hr
      (hw _ (by omega) hs _ (stage_probe v j).short)


theorem interpolation (he : 0 < η) (hx : 0 < ξ) (hη : η^7 ≤ ξ^4) (j : ℕ) :
    1 ≤ (128:ℝ)^j * ξ ∨ (amp j * η)^2 ≤ (128:ℝ)^j * ξ := by
  rcases le_total 1 ((128:ℝ)^j * ξ) with h|h
  · exact Or.inl h
  right
  have heq : amp j ^ 7 = ((128:ℝ)^j)^4 := by
    rw [amp,wt,← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm j (2*7),Nat.mul_comm j 4,pow_mul (4:ℝ) _ j,pow_mul (128:ℝ) _ j]
    norm_num
  have hu : (amp j * η)^7 ≤ ((128:ℝ)^j * ξ)^4 := by
    rw [mul_pow,mul_pow,heq]
    exact mul_le_mul_of_nonneg_left hη (by positivity)
  have ha := amp_pos j
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,Nat.mul_comm 2 7,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hu 2).trans
  rw [← pow_mul,show (4:ℕ)*2 = 7+1 by decide,pow_succ]
  exact mul_le_of_le_one_right (by positivity) h

end LogRank.Square.Fast.DoubleMark.Strong
