module

public import LogRank.BrookFluxTravel
public import LogRank.BrookRatesInverse
public import LogRank.BrookPeakAll
public import LogRank.BrookSource
public import LogRank.BrookFire

/-! The uniform bound for the whole spectral interval, then the original inverse. -/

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


theorem flow_transfer : FlowTransfer fireConstant := by
  intro Z _ k N f u L X hk hc hf hl hL _
  have hd : 2 ≤ k+k := by omega
  have h0 : 0 < k+k := by omega
  have h₁ : 1 ≤ k+k := by omega
  have hr : √((k+k:ℕ):ℝ)*L ≠ 0 := by
    have := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hl
    positivity
  have hbig : 2^160 ≤ L := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by decide : 160 ≤ 200)).trans ((one_le_div (by positivity)).mp (Fire.room hd hl hL).1)
  obtain ⟨A,hA⟩ := coupled_travel hf (Q_left u) h0 hr (bandTime (N+1)) (band u N)
  exact hA.transfer h₁ le_rfl
    (fun t ht => fire_estimate hc hd hl hL ht.1 ht.2)
    (fun t ht => source_le hc hk rfl (hA.small t) hbig ht.1 ht.2)

theorem inverse : Grade.BrookCap.Inverse fireConstant :=
  inverse_of_transfer
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 85 ≤ 6400)) flow_transfer

end LogRank.Square.Fast.Brook
