module

public import LogRank.BrookFluxTravel
public import LogRank.BasinRates
public import LogRank.BrookPeakAll
public import LogRank.BrookSource
public import LogRank.BasinSharp

/-! Use the successive spectral windows to reduce the input scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


theorem window_transfer : SharpTransfer := by
  intro Z _ k N f u L X hk hc hf hl hL _
  have hd : 2 ≤ k+k := by omega
  have h0 : 0 < k+k := by omega
  have h₁ : 1 ≤ k+k := by omega
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hr : √((k+k:ℕ):ℝ)*L ≠ 0 := by
    positivity
  have hbig : 2^160 ≤ L := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by decide : 160 ≤ 6400)).trans hl
  obtain ⟨A,hA⟩ := coupled_travel hf (Q_left u) h0 hr (bandTime (N+1)) (band u N)
  exact hA.transfer h₁ le_rfl
    (fun t ht => fire_estimate_sharp hc hd hl hL ht.1 ht.2)
    (fun t ht => source_le hc hk rfl (hA.small t) hbig ht.1 ht.2)

theorem window_inverse : Grade.BasinCap.Inverse := sharp_inverse window_transfer

end LogRank.Square.Fast.Brook
