import SecondPoleLinkShiftRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1700000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem shift_even_strict (t c s f O L D N Cc U Xs : F) (T : Γ)
    (h2 : v 2=1) (hs : T<v s) (hT : 1≤T) (ht : v t≤T) (hc : v c<v s)
    (hf : v f<1) (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (hn : v N≤1)
    (he : v Cc≤1) (hu : v U≤1) (hx : v Xs≤1)
    (h : 0=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*f+s*(U+t*Xs)-s^2*f-3*t^2*s) :
    v (s*f+3*t^2)≤T^2 ∧ (1<T → v (s*f+3*t^2)<T^2) := by
  have htp := zero_lt_one.trans_le hT
  have hsp := htp.trans hs
  have hT₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  have ht₃ : v (t^3)<v s*T^2 := by
    rw [map_pow]
    refine (pow_le_pow_left₀ zero_le ht 3).trans_lt ?_
    rw [pow_succ' T 2]
    exact mul_lt_mul_of_pos_right hs (pow_pos htp 2)
  have hh : T^2<v s*T^2 := lt_mul_of_one_lt_left (pow_pos htp 2) (hT.trans_lt hs)
  have small (x y : F) (ha : v x<v s*T^2) (hb : v y≤1) : v (x*y)<v s*T^2 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans_lt ha
  have hC : v c<v s*T^2 := hc.trans_le (le_mul_of_one_le_right zero_le (hT.trans hT₂))
  have hc' : v (2*c*t)<v s*T^2 := by
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_mul_of_nonneg_left (ht.trans hT₂) zero_le).trans_lt
      (mul_lt_mul_of_pos_right hc (pow_pos htp 2))
  have hA := v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (ho.trans_lt ((hT.trans hT₂).trans_lt hh))
      (small _ _ (ht.trans_lt (hT₂.trans_lt hh)) hl))
    (small (t^2) _ (by rw [map_pow];exact (pow_le_pow_left₀ zero_le ht _).trans_lt hh) hd))
    (small _ _ ht₃ hn)) (small _ _ hC he)) (small _ _ hc' hf.le)
  have hB : v (s*(U+t*Xs))≤v s*T := by
    rw [map_mul]
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply v.map_add_le (hu.trans hT)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans ht
  have hh' : s*(s*f+3*t^2)=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*f+s*(U+t*Xs) :=
    by linear_combination h
  constructor
  · apply (mul_le_mul_iff_right₀ hsp).mp
    rw [←map_mul,hh']
    exact v.map_add_le hA.le (hB.trans (mul_le_mul_of_nonneg_left hT₂ zero_le))
  intro h'
  apply (mul_lt_mul_iff_right₀ hsp).mp
  rw [←map_mul,hh']
  apply v.map_add_lt hA
  refine hB.trans_lt (mul_lt_mul_of_pos_left ?_ hsp)
  rw [pow_two]
  exact lt_mul_of_one_lt_right htp h'

theorem shift_even_scale (t s f : F)
    (h3 : v 3=1) (hs : max 1 (v t)<v s) (hf : v f<1)
    (he : v (s*f+3*t^2)≤(max 1 (v t))^2)
    (he' : 1<max 1 (v t) → v (s*f+3*t^2)<(max 1 (v t))^2) :
    (max 1 (v t))^2<v s ∧ v s*v f≤(max 1 (v t))^2 ∧
    (1<v t → v s*v f=v t^2) := by
  have hq : v (3*t^2)=v t^2 := by rw [map_mul,map_pow,h3,one_mul]
  have hsf : v s*v f≤(max 1 (v t))^2 := by
    have h := v.map_sub_le he (hq.trans_le (pow_le_pow_left₀ zero_le (le_max_right 1 (v t)) 2))
    rwa [add_sub_cancel_right,map_mul] at h
  have lt (ht : 1<v t) : v s*v f=v t^2 := by
    rw [max_eq_right ht.le] at hsf he'
    refine hsf.eq_or_lt.resolve_right ?_
    intro h'
    rw [←map_mul] at h'
    have h := v.map_sub_lt (he' ht) h'
    rw [add_sub_cancel_left,hq] at h
    exact h.false
  refine ⟨?_,hsf,lt⟩
  rcases le_or_gt (v t) 1 with ht|ht
  · rw [max_eq_left ht,one_pow]
    exact (le_max_left _ _).trans_lt hs
  rw [max_eq_right ht.le,←lt ht]
  exact mul_lt_of_lt_one_right (zero_lt_one.trans ((le_max_left _ _).trans_lt hs)) hf

#print axioms shift_even_strict
#print axioms shift_even_scale
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2100000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem shift_odd_strict (t c s r g O L D N Cc U V Xs Xr Z : F) (B T : Γ)
    (h2 : v 2=1) (h3 : v 3=1) (hb : 0<B) (hT : 1≤T)
    (ht : v t≤T) (hs : T^2<v s) (hc : v c<v s) (hr : v r<B) (hg : v g≤B)
    (ho : v O≤B) (hl : v L≤B) (hd : v D≤B) (hn : v N≤B)
    (he : v Cc≤B) (hu : v U<B) (hv : v V≤1) (hx : v Xs<B) (hy : v Xr≤1)
    (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*g+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-s^2*g-3*t^2*r) :
    v s*v g<T*B ∧ v g<B ∧ T*v g<B := by
  have hp := zero_lt_one.trans_le hT
  have hT₂ := le_mul_of_one_le_right (show 0≤T from zero_le) hT
  rw [←pow_two] at hT₂
  have hTS := hT₂.trans_lt hs
  have hsp := hp.trans hTS
  have hS := le_mul_of_one_le_right (show 0≤v s from zero_le) hT
  have ht' := ht.trans_lt (hTS.trans_le hS)
  have ht₂ : v (t^2)<v s*T := by
    rw [map_pow];exact (pow_le_pow_left₀ zero_le ht _).trans_lt (hs.trans_le hS)
  have ht₃ : v (t^3)<v s*T := by
    rw [map_pow]
    refine (pow_le_pow_left₀ zero_le ht 3).trans_lt ?_
    rw [pow_succ T 2]
    exact mul_lt_mul_of_pos_right hs hp
  have hc' : v (2*c*t)<v s*T := by
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_mul_of_nonneg_left ht zero_le).trans_lt (mul_lt_mul_of_pos_right hc hp)
  have small (x y : F) (ha : v x<v s*T) (hb' : v y≤B) : v (x*y)<v s*T*B := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hb' zero_le).trans_lt (mul_lt_mul_of_pos_right ha hb)
  have hO : v O<v s*T*B := ho.trans_lt (lt_mul_of_one_lt_left hb
    ((hT.trans_lt hTS).trans_le hS))
  have hA := v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt hO (small _ _ ht' hl)) (small _ _ ht₂ hd))
    (small _ _ ht₃ hn)) (small _ _ (hc.trans_le hS) he)) (small _ _ hc' hg)
  have hU : v (s*(U+t*Xs))<v s*T*B := by
    rw [map_mul,mul_assoc (v s)]
    apply mul_lt_mul_of_pos_left _ hsp
    apply v.map_add_lt (hu.trans_le (le_mul_of_one_le_left zero_le hT))
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ht zero_le).trans_lt (mul_lt_mul_of_pos_left hx hp)
  have hV : v (r*(V+t*Xr))<v s*T*B := by
    rw [mul_comm r]
    apply small _ _ _ hr.le
    apply v.map_add_lt ((hv.trans hT).trans_lt (hTS.trans_le hS))
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt ht'
  have hZ : v (s*r*Z)<v s*T*B := by
    rw [map_mul,map_mul v s r]
    exact (mul_le_of_le_one_right zero_le hz).trans_lt
      ((mul_lt_mul_of_pos_left hr hsp).trans_le (mul_le_mul_of_nonneg_right hS zero_le))
  have hR : v (3*t^2*r)<v s*T*B := by
    apply small _ _ _ hr.le
    rw [map_mul,h3,one_mul];exact ht₂
  have h' : v (s^2*g)<v s*T*B := by
    rw [show s^2*g=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*g+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-3*t^2*r
      by linear_combination h]
    exact v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt hA hU) hV) hZ) hR
  rw [map_mul,map_pow,pow_two,mul_assoc,mul_assoc (v s) T B] at h'
  have h₁ := (mul_lt_mul_iff_right₀ hsp).mp h'
  have h₂ : T*v g<B := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [←mul_assoc,←pow_two]
    exact (mul_le_mul_of_nonneg_right hs.le zero_le).trans_lt h₁
  exact ⟨h₁,(le_mul_of_one_le_left zero_le hT).trans_lt h₂,h₂⟩

#print axioms shift_odd_strict
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
