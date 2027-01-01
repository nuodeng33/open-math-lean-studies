module

public import LogRank.FacetFlowDisplay

/-! The outer contradiction from repeated removals with adaptive choices of response witnesses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open PaneFlow

variable [Nonempty H] [Nonempty L]

theorem start (hk : 100 ≤ (K:ℝ)) (hr : Ready K e U x y z Q s) :
    invariant ((K:ℝ)^1300) (toll H L K s) s (fun i => tens (x i) (y i)) z U Q := by
  have hk' : 0 < (K:ℝ) := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hr.lo
  have hc := toll_cap hk hs0 hr.mass
  refine ⟨hr.short,hc,?_⟩
  intro i hi
  have hz := div_le_div_of_nonneg_right ((hr.short.trans _).trans (hr.zunit i hi))
    (by positivity : 0 ≤ (K:ℝ)^1300)
  unfold guarded
  linarith only [hc,hz,toll_floor hk hr.lo,hr.signal i hi]

theorem outer (hK : 10^10 ≤ K) (hr : Ready K e U x y z Q s)
    (step : ∀ V ⊆ U, V.Nonempty → log ((U.card:ℝ) / V.card) ≤ (K:ℝ)^49000 →
      ∀ F : Matrix Z (H × L) ℝ, Contractive F →
      (∀ i ∈ V, s/2 ≤ z i ⬝ᵥ F *ᵥ tens (x i) (y i)) → display K s F) : False := by
  have hk : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have hk1 : 1 ≤ (K:ℝ) := by linarith
  have hk0 : 0 < K := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hr.lo
  refine no_removal (n := K^3000) (D := (K:ℝ)^46000) (by positivity)
    hr.nonempty (one_le_pow₀ hk1) (toll_pos (by positivity) hs0) (by positivity)
    (start hk hr) ?_
  intro V hv hn hl F hf hg
  rw [Nat.cast_pow,← pow_add] at hl
  rw [Nat.cast_pow]
  exact (step V hv hn hl F hf hg).remove hK hr hv hn
    (hl.trans (pow_le_pow_right₀ hk1 (by decide)))

end LogRank.FacetFlow
