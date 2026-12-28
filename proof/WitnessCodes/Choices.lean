module

public import WitnessCodes.Scales

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open SecondTerm MeasureTheory Filter Asymptotics
open scoped Topology Pointwise
variable {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {μ : ∀ n, Measure (Ω n)} {G : ∀ n, Set (Ω n)} {Y : ∀ n, Ω n → ι n → ℤ}
    {s e : ℕ → ℝ} {h : ℕ → ℕ}

theorem flexible (hh : Tendsto h atTop atTop) (hs : Tendsto s atTop atTop)
    (room : Tendsto (fun n => (h n:ℝ)*s n/T n) atTop atTop)
    {j : ℕ} (size : ∀ᶠ n in atTop, (h n:ℝ) ≤ T n ^ j) : Scale h s := by
  refine ⟨hh,hs,1/2,j,by norm_num,?_⟩
  filter_upwards [size,T_atTop.eventually (eventually_gt_atTop 0),
    room.eventually (eventually_ge_atTop 4)] with n cap pos low
  rw [le_div_iff₀ pos] at low
  exact ⟨by linarith only [low],cap⟩

theorem standard (hs : Tendsto s atTop atTop) :
    Scale (fun n => ⌈T n⌉₊) s := by
  refine ⟨tendsto_nat_ceil_atTop.comp T_atTop,hs,1/2,2,by norm_num,?_⟩
  filter_upwards [T_atTop.eventually (eventually_ge_atTop 2),
    hs.eventually (eventually_ge_atTop 4)] with n pt low
  have pos : 0 ≤ T n := by linarith
  constructor
  · linarith only [Nat.le_ceil (T n),
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) ⌈T n⌉₊)]
  nlinarith [Nat.ceil_lt_add_one pos]

theorem reduced {C : ℝ} (hc : 2 < C) (hs : Tendsto s atTop atTop)
    (ratio : Tendsto (fun n => T n/s n) atTop atTop) :
    Scale (fun n => ⌈C*T n / s n⌉₊) s := by
  have cp : 0 < C := by linarith
  have dest : Tendsto (fun n => C*T n / s n) atTop atTop := by
    simpa only [←mul_div_assoc] using ratio.const_mul_atTop cp
  refine ⟨tendsto_nat_ceil_atTop.comp dest,hs,1-2/C,2,
    sub_pos.mpr ((div_lt_one cp).mpr hc),?_⟩
  filter_upwards [T_atTop.eventually (eventually_ge_atTop 2),
    hs.eventually (eventually_ge_atTop C)] with n ht low
  have sp := cp.trans_le low
  have tp : 0 ≤ T n := by linarith
  constructor
  · rw [sub_sub_cancel, mul_assoc,div_mul_eq_mul_div,le_div_iff₀ cp]
    linarith only [(div_le_iff₀ sp).mp (Nat.le_ceil (C*T n / s n))]
  have b := (div_le_iff₀ sp).mpr (show C*T n ≤ T n*s n by
    rw [mul_comm C];gcongr)
  nlinarith [Nat.ceil_lt_add_one (show 0 ≤ C*T n / s n by positivity)]

end
end MultiplicationBudget.WitnessCodes
