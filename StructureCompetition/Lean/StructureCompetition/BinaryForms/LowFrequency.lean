module

public import StructureCompetition.BinaryForms.EntropyGap

/-! The explicit small-frequency bound on the logarithm of the Bombieri energy. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {b : ℝ}

theorem entropy_gap_bound (hb : b∈Ico (0:ℝ) 1) :
    entropyGap b≤b^2/(2*(1-b^2)) := by
  rcases hb.1.eq_or_lt with rfl|hl
  · rw [entropy_zero,zero_pow (by decide : 2≠0),zero_div]
  let f (t : ℝ) := t^2/(2*(1-b^2))-entropyGap t
  have hd (t) (ht : t∈Icc 0 b) :
      HasDerivAt f (t/(1-b^2)-entropySlope t) t := by
    have hh := ((hasDerivAt_id' t).fun_pow 2).div_const (2*(1-b^2))
    have he := entropy_deriv (show t∈Ico (0:ℝ) 1 from ⟨ht.1,ht.2.trans_lt hb.2⟩)
    convert hh.sub he using 1
    norm_num
    rw [←div_div, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun z => z/(1-b^2)-entropySlope z)
    hl (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have hv := sub_nonneg.mpr (slope_bound hb (Ioo_subset_Icc_self ht))
  rw [he,show f 0=0 by simp [f,entropy_zero],sub_zero,sub_zero] at hv
  rw [le_div_iff₀ hl,zero_mul] at hv
  exact sub_nonneg.mp hv

theorem entropy_small (hb : b∈Icc (0:ℝ) (1/48)) :
    entropyGap b≤1/4606 := by
  have hh := entropy_gap_bound (show b∈Ico (0:ℝ) 1 from
    ⟨hb.1,hb.2.trans_lt (by norm_num)⟩)
  have hs := pow_le_pow_left₀ hb.1 hb.2 2
  apply hh.trans
  rw [div_le_div_iff₀ (by linarith only [hs]) (by norm_num)]
  linarith only [hs]

theorem Dominant.log_energy (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) :
    log (energy d P)≤d*entropyGap (relativeMode d k)+2*log (d+1) := by
  have hp := zero_lt_one.trans_le hb.energy_one
  have hh := (g.entropy_window ha hd hb).2
  rw [logLoss,relativeEnergy,Real.log_div hp.ne' (by positivity),
    Real.log_pow,Nat.cast_sub hd,Nat.cast_one] at hh
  rw [entropyGap,relative_mode_eq hd,
    show (1-(1-2*(k/d:ℝ)))/2=k/d by ring]
  linarith only [hh]

theorem Dominant.low_energy (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 10^6≤d) (hb : Balanced d P) (hl : relativeMode d k≤1/48) :
    log (π*d*energy d P/2)≤26*d/100000 := by
  have hd' : 0<d := by omega
  have hh := entropy_small (show relativeMode d k∈Icc (0:ℝ) (1/48) from
    ⟨(g.relative hd').1,hl⟩)
  have hp := zero_lt_one.trans_le hb.energy_one
  rw [show π*d*energy d P/2=π/2*d*energy d P by ring,
    Real.log_mul (by positivity) hp.ne',Real.log_mul (by positivity) (by positivity)]
  linarith only [g.log_energy ha hd' hb,log_concentration_margin hd,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d : 0≤(d:ℝ)),Nat.cast_nonneg d (α := ℝ)]

end
end StructureCompetition.BinaryForms
