import SixSourceTopElimination
import SixConeConstants
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Common term-wise majorant in B-CUBE and B-THREE. W=D*z;
the normalized original source coefficient carries weight n-m.
No case-wise numerical proof is used for this algebraic bound. -/
theorem six_weighted_binomial_term (u c A W:ℝ) (n m i:ℕ)
    (hW:0≤W) (hA:0≤A) (hmi:i≤m) (hmn:m≤n)
    (hu:|u|≤A*W^(n-m)) (hc:|c|≤W/16):
    |u*(m.choose i:ℝ)*(-c)^(m-i)|≤
      (A*W^(n-i))*((m.choose i:ℝ)/16^(m-i)):=by
  have hchoose:0≤(m.choose i:ℝ):=by positivity
  have hpow:=pow_le_pow_left₀ (abs_nonneg c) hc (m-i)
  have hP:0≤(A*W^(n-m))*(m.choose i:ℝ):=by positivity
  rw [abs_mul,abs_mul,abs_of_nonneg hchoose,abs_pow,abs_neg]
  calc
    _≤(A*W^(n-m))*(m.choose i:ℝ)*(W/16)^(m-i):=
      mul_le_mul (mul_le_mul_of_nonneg_right hu hchoose) hpow (pow_nonneg (abs_nonneg _) _) hP
    _=A*(W^(n-m)*W^(m-i))*((m.choose i:ℝ)/16^(m-i)):=by rw [div_pow];ring
    _=_:=by rw [←pow_add,show n-m+(m-i)=n-i by omega]

theorem six_weighted_binomial_sum (u:ℕ→ℝ) (c A W:ℝ) (n hi i:ℕ)
    (hW:0≤W) (hA:0≤A) (hhi:hi≤n)
    (hu:∀ m,i≤m→m≤hi→|u m|≤A*W^(n-m))
    (hc:|c|≤W/16):
    |∑ m∈Finset.range (hi+1),u m*(m.choose i:ℝ)*(-c)^(m-i)|≤
      (A*W^(n-i))*(∑ m∈Finset.range (hi+1),(m.choose i:ℝ)/16^(m-i)):=by
  calc
    _≤∑ m∈Finset.range (hi+1),|u m*(m.choose i:ℝ)*(-c)^(m-i)|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ m∈Finset.range (hi+1),(A*W^(n-i))*((m.choose i:ℝ)/16^(m-i)):=by
      apply Finset.sum_le_sum
      intro m hm
      have hm':m≤hi:=Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      by_cases hmi:i≤m
      · exact six_weighted_binomial_term _ _ _ _ _ _ _ hW hA hmi (hm'.trans hhi) (hu m hmi hm') hc
      · have hzero:Nat.choose m i=0:=Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero]
    _=_:=by rw [Finset.mul_sum]

/-- The finite rational coefficient sums are exactly the published
list-fold constants, with zero binomial entries omitted. -/
theorem sixCoeffSum_even_exact (i:Fin 15):
    (∑ m∈Finset.range 15,(m.choose i.val:ℚ)/16^(m-i.val))=sixCoeffSum i.val 14:=by
  fin_cases i <;> decide +kernel

theorem sixCoeffSum_odd_exact (i:Fin 12):
    (∑ m∈Finset.range 12,(m.choose i.val:ℚ)/16^(m-i.val))=sixCoeffSum i.val 11:=by
  fin_cases i <;> decide +kernel

theorem sixEven_shift_bound_uniform (u:ℕ→ℝ) (c W:ℝ) (i:Fin 15)
    (hW:0≤W) (hc:|c|≤W/16)
    (h32:u 32=1) (h30:u 30=16*c)
    (hu:∀ m,i.val≤m→m≤14→|u (2*m)|≤W^(16-m)):
    |(sixSourceShiftEven u c).coeff i.val|≤W^(16-i.val)*
      ((sixCoeffSum i.val 14:ℝ)+(15-i.val:ℕ)*(Nat.choose 16 i.val:ℝ)/16^(16-i.val)):=by
  rw [six_source_even_eliminated u c i h32 h30]
  have h1:=six_weighted_binomial_sum (fun m=>u (2*m)) c 1 W 16 14 i.val
    hW (by norm_num) (by decide) (fun m hm hmi=>by simpa only [one_mul] using hu m hm hmi) hc
  simp only [one_mul] at h1
  have he:((∑ m∈Finset.range 15,(m.choose i.val:ℝ)/16^(m-i.val)))=(sixCoeffSum i.val 14:ℝ):=by
    have h := congrArg (fun x:ℚ=>(x:ℝ)) (sixCoeffSum_even_exact i)
    push_cast at h
    exact h
  rw [he] at h1
  have ha:0≤((15-i.val:ℕ):ℝ)*(Nat.choose 16 i.val:ℝ):=by positivity
  have h2:|((15-i.val:ℕ):ℝ)*(Nat.choose 16 i.val:ℝ)*(-c)^(16-i.val)|≤
      W^(16-i.val)*(((15-i.val:ℕ):ℝ)*(Nat.choose 16 i.val:ℝ)/16^(16-i.val)):=by
    rw [abs_mul,abs_of_nonneg ha,abs_pow,abs_neg]
    have hb:=pow_le_pow_left₀ (abs_nonneg c) hc (16-i.val)
    refine (mul_le_mul_of_nonneg_left hb ha).trans_eq ?_
    rw [div_pow];ring
  refine (abs_sub _ _).trans ?_
  calc
    _≤_:=add_le_add h1 h2
    _=_:=by ring

/-- The common odd bound prior to substituting q/Omega scale majorants. -/
theorem sixOdd_shift_bound_uniform (u:ℕ→ℝ) (c γ W:ℝ) (i:Fin 12)
    (hW:0≤W) (hc:|c|≤W/16)
    (h29:u 29=γ) (h31:u 31=0) (hg:γ≠0)
    (hu:∀ m,i.val≤m→m≤11→|u (2*m+1)/γ|≤50*W^(14-m)):
    |(sixSourceShiftOdd u c γ).coeff i.val|≤
      50*W^(14-i.val)*(sixCoeffSum i.val 11:ℝ)+
      (Nat.choose 12 i.val:ℝ) * |sixSourceQ u c γ| * (W/16)^(12-i.val)+
      (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ) * |sixSourceOmega u c γ| * (W/16)^(13-i.val)+
      (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(W/16)^(14-i.val):=by
  rw [six_source_odd_eliminated u c γ i h29 h31 hg]
  have h1:=six_weighted_binomial_sum (fun m=>u (2*m+1)/γ) c 50 W 14 11 i.val
    hW (by norm_num) (by decide) hu hc
  have he:((∑ m∈Finset.range 12,(m.choose i.val:ℝ)/16^(m-i.val)))=(sixCoeffSum i.val 11:ℝ):=by
    have h := congrArg (fun x:ℚ=>(x:ℝ)) (sixCoeffSum_odd_exact i)
    push_cast at h
    exact h
  rw [he] at h1
  have h2:|(Nat.choose 12 i.val:ℝ)*sixSourceQ u c γ*(-c)^(12-i.val)|≤
      (Nat.choose 12 i.val:ℝ) * |sixSourceQ u c γ| * (W/16)^(12-i.val):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤Nat.choose 12 i.val),abs_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc _) (by positivity)
  have h3:|((12-i.val:ℕ):ℝ)*(Nat.choose 13 i.val:ℝ)*sixSourceOmega u c γ*(-c)^(13-i.val)|≤
      (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ) * |sixSourceOmega u c γ| * (W/16)^(13-i.val):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤((12-i.val:ℕ):ℝ)*(Nat.choose 13 i.val:ℝ)),
      abs_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc _) (by positivity)
  have h4:|(Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(-c)^(14-i.val)|≤
      (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(W/16)^(14-i.val):=by
    rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)),
      abs_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ?_ h4
  refine (abs_sub _ _).trans ?_
  exact add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3

#print axioms six_weighted_binomial_sum
#print axioms sixEven_shift_bound_uniform
#print axioms sixOdd_shift_bound_uniform
end
end ChapterSixVolume
