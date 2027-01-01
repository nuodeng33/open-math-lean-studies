module

public import LogRank.RillDecay
public import LogRank.BrookRatesTail

/-! Apply the independent early-band test with the same adjustable discount. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {Z : Type} [Fintype Z] {d N s : ℕ} {f u : Coef Z d}
  {t η ξ L : ℝ} {P : Op Z d}

private theorem rate_power (hs : s ≤ d) :
    4^s * ((d:ℝ)+1) ≤ 2^(12*d) := by
  have hb : (d:ℝ)+1 ≤ 2^d := by
    exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4^s)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem rate_combine {I : Type} [Fintype I] {x y : I → ℝ} {A X : ℝ}
    (hd : 1 ≤ d) (ha : 0 ≤ A) (hx : 0 ≤ X)
    (h : A*en (x-y) ≤ (2:ℝ)^(12*d)*(4*X)) (g : A*en y ≤ (2:ℝ)^(12*d)*(4*X)) :
    A*en x ≤ (2:ℝ)^(16*d)*X := by
  have he : en x ≤ 2*(en (x-y)+en y) := by simpa using en_add (x-y) y
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 12*d+4 ≤ 16*d by omega)) hx)
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left he ha,h,g]

theorem weighted_read {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) (hn : 1 ≤ (16:ℝ)^(N+1)*η)
    (hu : en u ≤ 1) (hc : central u) (hf : f (empty Z d) = 0)
    (he : 0 < η) (hp : Moment.Contractive P) (hr : Cost (hankel u - P*hankel u) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0) (ha : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ n, 1 ≤ n → n ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*n) * en (read (P*H) (concat f f) n) ≤ η^2*(1+Angle.mass H))
    (hx : 0 < ξ) (hb : (4^d*η)^(2*m-1) ≤ ξ^m) (hs : s ≤ d) :
    L^(2*s) * en (read (letter (Q u) * bandDial u N t) (concat f f) s) ≤
      (2:ℝ)^(16*d)*(ξ/q (1/(m:ℝ)) t) := by
  have hq := q_pos (1/(m:ℝ)) t
  have hL := zero_le_one.trans hl
  by_cases h₀ : s = 0
  · subst s
    simp only [en_sum,read_nil,concat_nil,hf,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero,mul_zero]
    positivity
  have h₁ := one_le_pow₀ (n := d) (by norm_num : (1:ℝ) ≤ 4)
  rcases q_observation hm t (by positivity) hx.le hb with h|h
  · have hz : ∀ i, (letter (Q u)*bandDial u N t) (empty Z d) i = 0 := by
      intro i
      simp [Matrix.mul_apply,letter_zero]
    apply (rate_raw hl hs (projected_short (letter_short (Q_right u)) (bandDial_short u ht))
      hz ha).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h)
    have hpw := rate_power (Nat.zero_le d)
    rw [pow_zero,one_mul] at hpw
    exact hpw.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have ht' : (4^d*(2*exp t)*η)^2 ≤ 4*(ξ/q (1/(m:ℝ)) t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    exact le_of_eq (by ring)
  have he' : (2*exp t*η)^2 ≤ 4*(ξ/q (1/(m:ℝ)) t) := by
    apply le_trans _ ht'
    rw [mul_assoc ((4:ℝ)^d)]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h₁) 2
  have hpr := early_probe hc ht
  apply rate_combine (y := read (letter (Q u)*earlyDial u N t) (concat f f) s) hd
    (by positivity) (by positivity)
  · apply (rate_tail u ht he hn hl hs ha).trans
    rw [mul_right_comm]
    exact mul_le_mul (rate_power hs) he' (sq_nonneg _) (by positivity)
  have ht'' : 1 ≤ 4^d*(2*exp t) :=
    one_le_mul_of_one_le_of_one_le h₁
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr ht₀))
  exact Arc.read_price hd hl hs ha hu hpr ht'' (Or.inr ht') hp hp₀ hr
    (hw _ (Nat.one_le_iff_ne_zero.mpr h₀) hs _ hpr.short)

end LogRank.Square.Fast.Brook.Rill
