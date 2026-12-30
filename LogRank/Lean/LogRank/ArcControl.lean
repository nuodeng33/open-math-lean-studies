module

public import LogRank.ArcPeak
public import LogRank.ArcRead

/-! Pass from the corrected fourth moment to the original, unmodified pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}

open DoubleMark (allowance allowance_le)

private theorem height (hρ : 0 < ρ) (hρ' : ρ ≤ 252) (j : ℕ) :
    ρ^j ≤ ((16:ℝ)^j)^2 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ hρ.le (by linarith) _

private theorem absorb (hd : 1 ≤ d) (hk : k+k=d) :
    (2:ℝ)^(8*k) * quota d ≤ (2:ℝ)^(103*d)*(k.factorial:ℝ)^6 := by
  apply le_trans _ (allowance_le hd hk)
  rw [quota,← mul_assoc,← pow_add,allowance]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

private theorem control (hd : 1 ≤ d) (hk : k+k = d) (hρ : 0 < ρ) (hρ' : ρ ≤ 252)
    (hl : 4 ≤ L) (hf : DegreeLE f k) (hr : k*L ≤ r)
    (he : 0 < ξ) (hx : Cap v f r k N ρ X) (hX : X ≤ 90 * quota d * ξ) :
    ∀ j ≤ N, en ((stem Z d * G v N j)ᵀ *ᵥ f) ≤ 16^j * Real.sqrt (90 * (2:ℝ)^(103*d) * ξ) := by
  intro j hj
  apply (sq_le_sq₀ (en_nn _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hh : 0 < (k.factorial:ℝ)^6 := by positivity
  apply le_of_mul_le_mul_left _ hh
  have ht := stem_energy (G_symm v N j) (G_sq v N j) (bandMix_support v N j)
    (bandMix_cost v N j) (by norm_num) hl hf hr (by omega) (by decide : 1 ≤ 1) (by omega)
  rw [read_first] at ht
  have hb : 1 ≤ L := by linarith
  have hj' := hx j (Nat.le_succ_of_le hj)
  have hu := hj'.trans (mul_le_mul_of_nonneg_left hX (pow_pos hρ _).le)
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh.le
    (one_le_pow₀ hb)) (sq_nonneg _)) (ht.trans _)
  apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^(8*k))).trans
  have hw := mul_le_mul (height hρ hρ' j) (absorb hd hk) (by unfold quota; positivity)
    (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hw he.le]

private theorem price_final (hd : 2 ≤ d) :
    33800*(1+90*(2:ℝ)^(103*d)) ≤ 2^(114*d) := by
  have hh : 1 ≤ (2:ℝ)^(103*d) := one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 22+103*d ≤ 114*d by omega))
  rw [pow_add]
  linarith only [hh]

theorem inverse_envelope (hl : 4 ≤ L) (hr : 0 < r) (hbig : Large d r)
    (hkr : k*L ≤ r)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 252) (he : 0 < ξ)
    (hw : ∀ N j, j ≤ N → sqMean d (output r (viewAt v N j) f k) ≤ quota d * (ρ^j * ξ)) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(122*d)*ξ := by
  have hρ₀ := zero_lt_one.trans hρ
  obtain ⟨N,hN,hprice⟩ := window v f r k hρ he
  obtain ⟨X,hX,hcap,j,hj,hmax⟩ := caps_peak v f r k N hρ₀
  have he' := peak_estimate hr hbig hkd hk hc hρ₀ hρ' he hprice (hw N) hcap hX j hj hmax
  have hN' : 1 ≤ 16^N * Real.sqrt ξ := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [one_pow,mul_pow,Real.sq_sqrt he.le]
    exact hN.trans (mul_le_mul_of_nonneg_right (height hρ₀ hρ' _) he.le)
  let Y := Real.sqrt (90 * (2:ℝ)^(103*d) * ξ)
  have hb := dot_bound (control hd hkd hρ₀ hρ' hl hk hkr he hcap he') hf hv hz
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr he) hN'
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hY : Y^2 = 90 * (2:ℝ)^(103*d) * ξ := Real.sq_sqrt (by positivity)
  have hh := scalar_square (Real.sqrt ξ) Y
  rw [Real.sq_sqrt he.le,hY] at hh
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (130*((4:ℝ)^d)^2))).trans
  have hh' := mul_le_mul_of_nonneg_left (price_final (d := d) (by omega))
    (show (0:ℝ) ≤ 2^(8*d) by positivity)
  rw [← pow_add,show 8*d+114*d = 122*d by omega] at hh'
  apply le_trans _ (mul_le_mul_of_nonneg_right hh' he.le)
  rw [pow_mul (2:ℝ) 8 d,show (2:ℝ)^8=4^4 by norm_num,
    ← pow_mul (4:ℝ) 4 d,Nat.mul_comm 4 d,pow_mul (4:ℝ) d 4]
  exact le_of_eq (by ring)

end LogRank.Square.Fast.Arc
