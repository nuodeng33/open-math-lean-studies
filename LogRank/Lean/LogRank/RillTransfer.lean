module

public import LogRank.RillRate
public import LogRank.RillFlow
public import LogRank.RillSource
public import LogRank.BrookFluxTravel

/-! A fixed precision parameter suffices for every degree once the window scale is large enough. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

theorem window_transfer {n : ℕ} (hn : 1 ≤ n) : SharpTransfer n := by
  intro Z _ k N f u L X hk hc hf hl hroom hL _
  have h0 : 0 < k+k := by omega
  have h₁ : 1 ≤ k+k := by omega
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hr : √((k+k:ℕ):ℝ)*L ≠ 0 := by
    positivity
  have hbig : 2^160 ≤ L := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by decide : 160 ≤ 6400)).trans hl
  obtain ⟨A,hA⟩ := coupled_travel hf (Q_left u) h0 hr (bandTime (N+1)) (band u N)
  exact travel (gap hn).1 (gap hn).2 hA h₁ le_rfl
    (fun t ht => estimate hn hc h0 hl hroom hL ht.2)
    (fun t ht => Rill.source_le hn hroom hc hk rfl (hA.small t) hbig ht.1 ht.2)

theorem window_inverse {n : ℕ} (hn : 8 ≤ n) : Grade.RillCap.Inverse n :=
  sharp_inverse (by omega) (window_transfer (by omega))

end LogRank.Square.Fast.Brook.Rill
