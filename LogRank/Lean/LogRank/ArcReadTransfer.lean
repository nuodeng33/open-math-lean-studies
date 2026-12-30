module

public import LogRank.ArcReadPrice

/-! Transfer between the corrected lift and the original measurements. -/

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

variable {r C : ℝ}

theorem bent_upper_degree (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hf : DegreeLE f k)
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ C*k*L)
    (hx : ∀ s ≤ k, L^(2*s) * en (read (stem Z d * G) f s) ≤ X) :
    en (liftT r (bent B * G) f k) ≤
      (2:ℝ)^(9*k) * C^(2*k) * (k.factorial:ℝ)^2 * X := by
  have hl' := le_trans ha hl
  have hu (s : ℕ) (hsk : s ≤ k) :
      L^(2*s) * en (read (bent B * G) f s) ≤ (2:ℝ)^(4*k) * X := by
    cases s with
    | zero =>
      have h₀ : read (bent B * G) f 0 = read (stem Z d * G) f 0 := by
        funext x
        rw [read_nil,read_nil]
      rw [h₀]
      exact (hx 0 hsk).trans (le_mul_of_one_le_left
        ((mul_nonneg (pow_nonneg (zero_le_one.trans hl') _) (en_nn _)).trans (hx 0 hsk))
        (one_le_pow₀ (by norm_num)))
    | succ s =>
      exact bent_reads_degree hs hi he hc ha hl hf (fun i _ hu => hx i hu) _
        (by omega) hsk
  apply (lift_upper hC hl' hr hr' hu).trans_eq
  rw [show 9*k = 5*k+4*k by omega,pow_add]
  ring

theorem bent_upper (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hC : 1 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ C*d*L)
    (hx : ∀ s ≤ d, L^(2*s) * en (read (stem Z d * G) f s) ≤ X) :
    en (liftT r (bent B * G) f d) ≤
      (2:ℝ)^(9*d) * C^(2*d) * (d.factorial:ℝ)^2 * X :=
  bent_upper_degree hs hi he hc ha hl (degreeLE_self f) hC hr hr' hx

theorem stem_lower (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hf : DegreeLE f k) (hr : k*L ≤ r)
    (hp : 1 ≤ s) (hk : s ≤ k) :
    L^(2*s) * (k.factorial:ℝ)^2 * en (read (stem Z d * G) f s) ≤
      (2:ℝ)^(4*k)* en (liftT r (bent B * G) f k) := by
  let Y := en (liftT r (bent B * G) f k)
  have hf' : 0 < (k.factorial:ℝ)^2 := by positivity
  have hu (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ k) :
      L^(2*i) * en (read (bent B * G) f i) ≤ Y / (k.factorial:ℝ)^2 := by
    rw [le_div_iff₀ hf',mul_right_comm]
    exact lift_lower (ha.trans hl) hr hi (bent B * G) f
  have hv := stem_reads_degree hs hi he hc ha hl hf hu s hp hk
  rw [← mul_div_assoc,le_div_iff₀ hf',mul_right_comm] at hv
  exact hv

theorem stem_energy (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hf : DegreeLE f k) (hr : k*L ≤ r)
    (hkd : k ≤ d) (hp : 1 ≤ s) (hk : s ≤ k) :
    (k.factorial:ℝ)^6 * L^(4*s) * en (read (stem Z d * G) f s)^2 ≤
      (2:ℝ)^(8*k)* energy r (bent B * G) f k d := by
  let U := liftT r (bent B * G) f k
  have hl' := zero_le_one.trans (ha.trans hl)
  have hh : (k.factorial:ℝ)^3 * L^(2*s) * en (read (stem Z d * G) f s) ≤
      (2:ℝ)^(4*k) * sqMean d (poly U) := by
    rw [poly_pair hkd U (liftT_inv _ _ _ _)]
    have ht := mul_le_mul_of_nonneg_left (stem_lower hs hi he hc ha hl hf hr hp hk)
      (Nat.cast_nonneg k.factorial)
    unfold U
    exact (le_of_eq (by ring)).trans (ht.trans_eq (by ring))
  have hu := pow_le_pow_left₀ (mul_nonneg (by positivity) (en_nn _)) hh 2
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    show 2*s*2=4*s by omega,show 4*k*2=8*k by omega] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sqMean_fourth (poly U)) (by positivity))

end LogRank.Square.Fast.Arc
