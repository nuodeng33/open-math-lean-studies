module
public import TraceOriginalH
public import RollingFourier.AsymptoticBounds
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Real Finset ActivationBudget
noncomputable section

/-- The original small exponent is uniformly o(1), with its tail condition
proved from L_g≤L_1≤log₂ n rather than imposed on the user of the lemma. -/
theorem original_eta_uniform (ε:ℝ) (hε:0<ε) :
    ∃ L₀:ℝ,16≤L₀ ∧ ∀ Lg L1 n:ℝ,
      L₀≤Lg→Lg≤L1→L1≤logTwo n→(2:ℝ)^10000≤n →
      canonCExp*(1/(Real.log Lg/Real.log 2)^3+
        (Real.log Lg/Real.log 2)/Lg+
        L1*(Real.log L1/Real.log 2)*n^(-1/10:ℝ))≤ε := by
  obtain ⟨L₀,hL₀,hvanish⟩:=rolling_eta_vanishes canonCExp ε canonCExp_pos hε
  refine ⟨L₀,hL₀,?_⟩
  intro Lg L1 n hLg hL1 ht hn
  have hLgpos:0<Lg:=by linarith
  have hL1pos:0<L1:=hLgpos.trans_le hL1
  have hn256:(256:ℝ)≤n:=(by norm_num : (256:ℝ)≤2^8).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 8≤10000)).trans hn)
  have hnpos:0<n:=by linarith only [hn256]
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlogn:0<logTwo n:=div_pos (Real.log_pos (by linarith only [hn256])) hlog2
  let t:=logTwo n
  let ug:=Real.log Lg/Real.log 2
  let u1:=Real.log L1/Real.log 2
  have hug:0<ug:=div_pos (Real.log_pos (by linarith only [hL₀,hLg])) hlog2
  have hu1:0<u1:=div_pos (Real.log_pos (by linarith only [hL₀,hLg,hL1])) hlog2
  have ht_le_n:t≤n:=by
    have h:=Real.log_le_sub_one_of_pos (by positivity : 0<n/2)
    rw [Real.log_div hnpos.ne' (by norm_num)] at h
    change Real.log n/Real.log 2≤n
    exact (div_le_iff₀ hlog2).2 (by nlinarith only [h,log2_bounds.1,log2_bounds.2,hnpos])
  have hu1le:u1≤t:=div_le_div_of_nonneg_right
    (Real.log_le_log hL1pos (ht.trans ht_le_n)) hlog2.le
  have hugle:ug≤t:=(div_le_div_of_nonneg_right (Real.log_le_log hLgpos hL1) hlog2.le).trans hu1le
  have htail:L1*u1*n^(-1/10:ℝ)≤1/ug^3:=by
    apply (le_div_iff₀ (by positivity : 0<ug^3)).2
    have ht_le:t≤200*n^(1/100:ℝ):=by
      have h:=log2_le_rpow n (1/100) hnpos (by norm_num)
      have hden:(1/200:ℝ)≤(1/100:ℝ)*Real.log 2:=by linarith [log2_bounds.1]
      refine h.trans ((div_le_iff₀ (by positivity)).2 ?_)
      nlinarith only [hden,Real.rpow_pos_of_pos hnpos (1/100:ℝ)]
    have hprod:L1*u1*ug^3≤t^5:=by
      calc L1*u1*ug^3 ≤ t*t*t^3:=by gcongr
           _=t^5:=by ring
    have hpow:t^5≤(200:ℝ)^5*n^(1/20:ℝ):=by
      have h:=pow_le_pow_left₀ hlogn.le ht_le 5
      rw [mul_pow,←Real.rpow_natCast (n^(1/100:ℝ)),←Real.rpow_mul hnpos.le] at h
      norm_num at h
      norm_num [t]
      exact h
    have hmul:n^(1/20:ℝ)*n^(-1/10:ℝ)=n^(-1/20:ℝ):=by
      rw [←Real.rpow_add hnpos]; norm_num
    have hnpow:(200:ℝ)^5≤n^(1/20:ℝ):=by
      have h:=Real.rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ)≤1/20)
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at h
      norm_num at h
      have hsmall:(200:ℝ)^5≤(2:ℝ)^(40:ℕ):=by norm_num
      exact hsmall.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 40≤500)).trans h)
    have hfin:(200:ℝ)^5*n^(-1/20:ℝ)≤1:=by
      rw [show (-1/20:ℝ)=-(1/20:ℝ) by ring,Real.rpow_neg hnpos.le,mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnpos _)]
      simpa using hnpow
    calc L1*u1*n^(-1/10:ℝ)*ug^3 = (L1*u1*ug^3)*n^(-1/10:ℝ):=by ring
      _≤ t^5*n^(-1/10:ℝ):=mul_le_mul_of_nonneg_right hprod (by positivity)
      _≤ ((200:ℝ)^5*n^(1/20:ℝ))*n^(-1/10:ℝ):=mul_le_mul_of_nonneg_right hpow (by positivity)
      _=(200:ℝ)^5*n^(-1/20:ℝ):=by rw [mul_assoc,hmul]
      _≤1:=hfin
  exact hvanish Lg L1 n hLg hL1pos hnpos htail
#print axioms original_eta_uniform
end
end MultiplicationBudget.RollingFourier
