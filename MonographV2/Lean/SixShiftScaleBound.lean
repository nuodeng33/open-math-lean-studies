import SixWeightedBinomial
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem sixShiftBound_even_real (i:Fin 15) (r:ℚ):
    (sixShiftBound (2*i.val) r:ℝ)=
      (68/5:ℝ)^(16-i.val)*((sixCoeffSum i.val 14:ℝ)+
        (15-i.val:ℕ)*(Nat.choose 16 i.val:ℝ)/16^(16-i.val)):=by
  have hdiv:2*i.val/2=i.val:=by omega
  have hmod:(2*i.val)%2=0:=by omega
  unfold sixShiftBound
  rw [hdiv,hmod,ite_eq_left rfl]
  push_cast
  rfl

theorem sixShiftBound_odd_real (i:Fin 12) (r:ℚ):
    (sixShiftBound (2*i.val+1) r:ℝ)=
      50*(68/5:ℝ)^(14-i.val)*(sixCoeffSum i.val 11:ℝ)+
      (Nat.choose 12 i.val:ℝ)*(68/5/16:ℝ)^(12-i.val)*(r:ℝ)+
      (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ)*(68/5/16:ℝ)^(13-i.val)*(19/3:ℝ)+
      (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(68/5/16:ℝ)^(14-i.val):=by
  have hdiv:(2*i.val+1)/2=i.val:=by omega
  have hmod:(2*i.val+1)%2≠0:=by omega
  have hne:2*i.val+1≠25:=by omega
  unfold sixShiftBound
  rw [hdiv,ite_eq_right hmod,ite_eq_right hne]
  push_cast
  norm_num

/-- Published even row bound (5), with the original B_j and arbitrary
nonnegative common scaling z. -/
theorem sixSourceEven_scaled_bound (u:ℕ→ℝ) (c z:ℝ) (r:ℚ) (i:Fin 15)
    (hz:0≤z) (hc:|c|≤(68/5:ℝ)*z/16)
    (h32:u 32=1) (h30:u 30=16*c)
    (hu:∀ m,i.val≤m→m≤14→|u (2*m)|≤((68/5:ℝ)*z)^(16-m)):
    |(sixSourceShiftEven u c).coeff i.val|≤
      (sixShiftBound (2*i.val) r:ℝ)*z^(16-i.val):=by
  have h:=sixEven_shift_bound_uniform u c ((68/5:ℝ)*z) i (by positivity) hc h32 h30 hu
  rw [sixShiftBound_even_real]
  refine h.trans_eq ?_
  rw [mul_pow]
  ring

/-- Published odd row bound (5), including the genuine simultaneous q
and Omega weights. Valid for every original central/outer box radius r. -/
theorem sixSourceOdd_scaled_bound (u:ℕ→ℝ) (c γ z:ℝ) (r:ℚ) (i:Fin 12)
    (hz:0≤z) (hc:|c|≤(68/5:ℝ)*z/16)
    (hq:|sixSourceQ u c γ|≤(r:ℝ)*z^2) (hΩ:|sixSourceOmega u c γ|≤(19/3:ℝ)*z)
    (h29:u 29=γ) (h31:u 31=0) (hg:γ≠0)
    (hu:∀ m,i.val≤m→m≤11→|u (2*m+1)/γ|≤50*((68/5:ℝ)*z)^(14-m)):
    |(sixSourceShiftOdd u c γ).coeff i.val|≤
      (sixShiftBound (2*i.val+1) r:ℝ)*z^(14-i.val):=by
  let W:ℝ:= (68/5:ℝ)*z
  have hW:0≤W:=by dsimp [W];positivity
  have h:=sixOdd_shift_bound_uniform u c γ W i hW hc h29 h31 hg hu
  refine h.trans ?_
  calc
    _≤50*W^(14-i.val)*(sixCoeffSum i.val 11:ℝ)+
        (Nat.choose 12 i.val:ℝ)*((r:ℝ)*z^2)*(W/16)^(12-i.val)+
        (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ)*((19/3:ℝ)*z)*(W/16)^(13-i.val)+
        (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(W/16)^(14-i.val):=by
      have hq' :=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq (by positivity:(0:ℝ)≤Nat.choose 12 i.val))
        (pow_nonneg (div_nonneg hW (by norm_num:(0:ℝ)≤16)) (12-i.val))
      have hΩ' :=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΩ (by positivity:(0:ℝ)≤((12-i.val:ℕ):ℝ)*(Nat.choose 13 i.val:ℝ)))
        (pow_nonneg (div_nonneg hW (by norm_num:(0:ℝ)≤16)) (13-i.val))
      exact add_le_add (add_le_add (add_le_add (le_refl _) hq') hΩ') (le_refl _)
    _=_:=by
      rw [sixShiftBound_odd_real]
      have hWdiv:W/16=(68/5/16:ℝ)*z:=by dsimp [W];ring
      rw [hWdiv]
      dsimp [W]
      simp only [mul_pow]
      have hzq:z^2*z^(12-i.val)=z^(14-i.val):=by
        rw [←pow_add,show 2+(12-i.val)=14-i.val by omega]
      have hzΩ:z*z^(13-i.val)=z^(14-i.val):=by
        rw [←pow_succ',show (13-i.val)+1=14-i.val by omega]
      linear_combination
        ((Nat.choose 12 i.val:ℝ)*(r:ℝ)*(68/5/16:ℝ)^(12-i.val))*hzq+
        (((12-i.val:ℕ):ℝ)*(Nat.choose 13 i.val:ℝ)*(19/3:ℝ)*(68/5/16:ℝ)^(13-i.val))*hzΩ

#print axioms sixSourceEven_scaled_bound
#print axioms sixSourceOdd_scaled_bound
end
end ChapterSixVolume
