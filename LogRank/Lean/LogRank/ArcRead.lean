module

public import LogRank.ArcReadGain

/-! The corrected output is bounded by the measurements on the original slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}

variable {v : Coef Z d} {t η C r : ℝ} {P : Op Z d}

theorem output_upper (hk : k + k = d)
    (hs : Gᵀ = G) (hi : G * G = G) (he : G * B = G * B * kronecker G G)
    (hc : Cost B (A^2)) (ha : 1 ≤ A) (hl : A ≤ L)
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ C*d*L)
    (hq : ∀ s ≤ d, L^(2*s) * en (read (stem Z d * G) (concat f f) s) ≤ X) :
    sqMean d (output r (bent B * G) f k) ≤
      (2:ℝ)^(9*d)*C^(2*d)*(d.factorial:ℝ)^3*X := by
  unfold output
  rw [sqMean_smul]
  apply (mul_le_of_le_one_left (sqMean_nn _) (lead_le k)).trans
  rw [hk]
  apply (poly_le le_rfl _).trans
  exact (mul_le_mul_of_nonneg_left (bent_upper hs hi he hc ha hl hC hr hr' hq)
    (Nat.cast_nonneg d.factorial)).trans_eq (by ring)

theorem output_price (hd : 1 ≤ d) (hk : k+k=d)
    (hs : Gᵀ = G) (hi : G * G = G) (he : G * B = G * B * kronecker G G)
    (hc : Cost B (A^2)) (ha : 1 ≤ A) (hl : A ≤ L)
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ C*d*L)
    (hf : en (dilate (d*L) f) ≤ 1) (hz : f (empty Z d) = 0)
    (hv : en v ≤ 1) (hh : Probe v t (stem Z d * G)) (ht : 1 ≤ t)
    (hp : Moment.Contractive P) (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hres : Cost (hankel v - P*hankel v) (η^2))
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H))
    (hx : 1 ≤ X ∨ (t*η)^2 ≤ X) :
    sqMean d (output r (bent B * G) f k) ≤
      (2:ℝ)^(21*d)*C^(2*d)*(d.factorial:ℝ)^3*X := by
  have hX : 0 ≤ X := hx.elim (zero_le_one.trans ·) ((sq_nonneg _).trans ·)
  have hu (s : ℕ) (h : s ≤ d) :
      L^(2*s)*en (read (stem Z d * G) (concat f f) s) ≤ (2:ℝ)^(12*d)*X := by
    cases s with
    | zero =>
      rw [en_sum,Fintype.sum_unique,read_nil,concat_nil,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),
        mul_zero]
      positivity
    | succ s =>
      exact read_price hd (ha.trans hl) h hf hv hh ht hx hp hp₀ hres (hw _ (by omega) h _ hh.short)
  apply (output_upper hk hs hi he hc ha hl hC hr hr' hu).trans_eq
  rw [show 21*d=9*d+12*d by omega,pow_add]
  ring

end LogRank.Square.Fast.Arc
