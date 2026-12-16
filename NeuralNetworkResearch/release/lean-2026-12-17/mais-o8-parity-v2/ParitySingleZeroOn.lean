import ParitySingleAway

/-! Actual active-zero case: a positive reserve forbids recurrent returns
from the off half-step when readout amplitudes contract. The reserve
argument uses only the exact logistic step, not a frozen spectrum. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Filter Real Mixed MeasureTheory
open scoped Topology
attribute [local irreducible] live

private theorem no_lower_positive {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hb : ∀ᶠ n in atTop, r ≤ f n) : False := by
  obtain ⟨n,h',h⟩ := (hb.and (hf.eventually (gt_mem_nhds hr))).exists
  exact h.not_ge h'

private theorem at_even_from (n : ℕ) : Tendsto (fun j : ℕ => n+2*j) atTop atTop := by
  simpa only [add_comm n] using parity_time n

theorem active_zero_fixed_of_contract {Y : ℕ → State} {η : ℝ} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (ho : label t * normal (live L U) t < 0)
    (hzero : normal (insert t (live L U)) t = 0)
    {θ l : ℝ} (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hl : 0 < l) (hrates : ∀ᶠ n in atTop, l ≤ rate Y n ∧ rate Y n ≤ θ) :
    ∀ᶠ n in atTop, live L (u (Y n)) = insert t (live L U) := by
  classical
  let F := live L U
  let G := insert t F
  let z (n : ℕ) := g (u (Y n)) t
  let b (n : ℕ) := signedRead t (Y n)
  let P (n : ℕ) := amplitude Y n
  let γ := -(label t * normal F t)
  have hγ : 0 < γ := neg_pos.mpr ho
  have hp (n : ℕ) : 0 < P n := abs_pos.mpr (ha0 n)
  have haP : Tendsto P atTop (𝓝 0) := by simpa [P,amplitude] using ha.abs
  have hzlim : Tendsto z atTop (𝓝 0) := ht ▸ g_limit hu t
  have hb0 (n : ℕ) : b n ≠ 0 := signedRead_ne t (ha0 n)
  let B := (∑ i ∈ F, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t)) +
    (∑ i ∈ G, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t)) + 1
  have hB0 (M : Finset Site) :
      0 ≤ ∑ i ∈ M, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t) := by
    apply sum_nonneg
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    have hx : 0 ≤ ip (x i) (x t) := by unfold ip x; positivity
    positivity
  have hB : 0 < B := by unfold B; linarith only [hB0 F,hB0 G]
  have htail (M : Finset Site) (hM : M=F ∨ M=G) :
      ∀ᶠ n in atTop, correction M t (Y n) ≤ B := by
    apply Eventually.mono ((correction_limit ha hu M t).eventually
      (gt_mem_nhds (show (∑ i ∈ M, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t)) < B from by
        rcases hM with rfl|rfl <;> unfold B <;> linarith only [hB0 F,hB0 G])))
    exact fun _ hn => hn.le
  have hθ2 : 0 < 1-θ^2 := by nlinarith only [hθ,hθ0,mul_pos (sub_pos.mpr hθ) (by linarith : 0 < 1+θ)]
  let K := η*B/(1-θ^2)
  have hK : 0 < K := div_pos (mul_pos he hB) hθ2
  have hK_eq : K*(1-θ^2) = η*B := by unfold K; exact div_mul_cancel₀ _ hθ2.ne'
  have hsmall : 0 < η*γ*l/(2*η*B+K) := by positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventual_mask_eq hu ht huniq).and ((oriented_alternates ha0 hAlt t).and
      (hrates.and ((htail F (.inl rfl)).and ((htail G (.inr rfl)).and
        (haP.eventually (gt_mem_nhds hsmall)))))))
  have hM (n : ℕ) (hn : T≤n) :
      live L (u (Y n)) = if 0 < z n then G else F := (hT n hn).1
  have hsign (n : ℕ) (hn : T≤n) : 0 < b (n+1) ↔ ¬0 < b n := (hT n hn).2.1
  have hR (n : ℕ) (hn : T≤n) : l * P n ≤ P (n+1) ∧ P (n+1) ≤ θ * P n := by
    have hh := (hT n hn).2.2.1
    exact ⟨(le_div_iff₀ (hp n)).mp hh.1, (div_le_iff₀ (hp n)).mp hh.2⟩
  have hp_mono (n : ℕ) (hn : T≤n) : P (n+1) ≤ P n :=
    (hR n hn).2.trans (by linarith only [mul_lt_mul_of_pos_right hθ (hp n)])
  have hp_sq (n : ℕ) (hn : T≤n) : P (n+1)^2 ≤ θ^2 * P n^2 := by
    have h := pow_le_pow_left₀ (hp (n+1)).le (hR n hn).2 2
    rwa [mul_pow] at h
  have hb_pos {n : ℕ} (h : 0 < b n) : b n = P n := by
    change signedRead t (Y n) = |a (Y n)|
    rw [←abs_signedRead t (Y n),abs_of_pos h]
  have hb_neg {n : ℕ} (h : ¬0 < b n) : b n = -P n := by
    have h' : b n < 0 := lt_of_le_of_ne (le_of_not_gt h) (hb0 n)
    change signedRead t (Y n) = -|a (Y n)|
    rw [←abs_signedRead t (Y n),abs_of_neg h',neg_neg]
  have hstep (n : ℕ) (hn : T≤n) :
      z (n+1) = if 0 < z n then
        z n - η*P n^2*correction G t (Y n)
      else z n - η*γ*b n - η*P n^2*correction F t (Y n) := by
    have hh := oriented_gate_step η (Y n) t
    dsimp only at hh
    change g (u (update L eps η (Y n))) t = _ at hh
    rw [←hy n,hM n hn,←sq_abs (a (Y n))] at hh
    by_cases hpz : 0 < z n
    · rw [if_pos hpz,hzero] at hh
      rw [if_pos hpz]
      simpa only [mul_zero,add_zero] using hh
    · rw [if_neg hpz] at hh
      rw [if_neg hpz]
      change g (u (Y (n+1))) t = _ at hh
      dsimp only [z,P,amplitude,γ,b]
      linarith only [hh]
  have hcf (n : ℕ) (hn : T≤n) : correction F t (Y n) ≤ B := (hT n hn).2.2.2.1
  have hcg (n : ℕ) (hn : T≤n) : correction G t (Y n) ≤ B := (hT n hn).2.2.2.2.1
  have hsmallP (n : ℕ) (hn : T≤n) :
      (2*η*B+K)*P n < η*γ*l := by
    have h := (lt_div_iff₀ (show 0 < 2*η*B+K by positivity)).mp (hT n hn).2.2.2.2.2
    nlinarith only [h]
  have hpair (n : ℕ) (hn : T≤n) (hb : 0 < b n) (hz : z n ≤ 0) :
      0 < b (n+2) ∧ z (n+2) < z n := by
    have hneg : ¬0 < b (n+1) := by have := hsign n hn; tauto
    have hb2 := (hsign (n+1) (by omega)).mpr hneg
    have h0 := hstep n hn
    rw [if_neg hz.not_gt,hb_pos hb] at h0
    have hmid : z (n+1) < z n := by
      linarith only [h0,mul_pos (mul_pos he hγ) (hp n),
        mul_nonneg (mul_nonneg he.le (sq_nonneg (P n))) (correction_nonneg F t (Y n))]
    have h1 := hstep (n+1) (by omega)
    rw [if_neg (hmid.trans_le hz).not_gt,hb_neg hneg] at h1
    have hD : 0 < P n-P (n+1) :=
      sub_pos.mpr ((hR n hn).2.trans_lt (mul_lt_of_lt_one_left (hp n) hθ))
    have hk := mul_pos (mul_pos he hγ) hD
    have hC0 := mul_nonneg (mul_nonneg he.le (sq_nonneg (P n))) (correction_nonneg F t (Y n))
    have hC1 := mul_nonneg (mul_nonneg he.le (sq_nonneg (P (n+1)))) (correction_nonneg F t (Y (n+1)))
    exact ⟨hb2,by nlinarith only [h0,h1,hC0,hC1,hk]⟩
  have hallpos (n : ℕ) (hn : T≤n) (hb : 0 < b n) : 0 < z n := by
    by_contra! hbad
    have zbase := (hpair n hn hb hbad).2.trans_le hbad
    have grow (j : ℕ) : 0 < b (n+2+2*j) ∧ z (n+2+2*j) ≤ z (n+2) := by
      induction j with
      | zero => simpa using (hpair n hn hb hbad).1
      | succ k ih =>
        rw [show n+2+2*(k+1)=n+2+2*k+2 by omega]
        obtain ⟨h1,h2⟩ := hpair (n+2+2*k) (by omega) ih.1 (ih.2.trans zbase.le)
        exact ⟨h1,h2.le.trans ih.2⟩
    exact no_lower_positive (by simpa [Function.comp_apply] using
      (hzlim.comp (at_even_from (n+2))).neg) (neg_pos.mpr zbase)
      (.of_forall fun k => neg_le_neg (grow k).2)
  let R (n : ℕ) := z n - K * P n^2
  have stepR (n : ℕ) (hn : T≤n) (hR0 : 0 < R n) : R n ≤ R (n+1) := by
    have hz : 0 < z n := by unfold R at hR0; nlinarith only [hR0,mul_nonneg hK.le (sq_nonneg (P n))]
    have H := hstep n hn
    rw [if_pos hz] at H
    have h1 := mul_le_mul_of_nonneg_left (hcg n hn) (mul_nonneg he.le (sq_nonneg (P n)))
    have h2 := mul_le_mul_of_nonneg_left (hp_sq n hn) hK.le
    have h3 := congrArg (fun x : ℝ => x * P n^2) hK_eq
    unfold R
    linarith only [H,h1,h2,h3]
  have no_reserve (n : ℕ) (hn : T≤n) : R n ≤ 0 := by
    by_contra! hR0
    have hm (k : ℕ) (hk : n≤k) : R n ≤ R k := by
      induction k,hk using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ih.trans (stepR j (hn.trans hj) (hR0.trans_le ih))
    have hlim : Tendsto R atTop (𝓝 0) := by unfold R; simpa using hzlim.sub ((haP.pow 2).const_mul K)
    exact no_lower_positive hlim hR0 ((eventually_ge_atTop n).mono hm)
  have no_cross (n : ℕ) (hn : T≤n) (hp0 : 0 < z n) (hb : ¬0 < b (n+1)) : 0 < z (n+1) := by
    by_contra! hz
    have h0 := hstep n hn
    rw [if_pos hp0] at h0
    have h1 := hstep (n+1) (by omega)
    rw [if_neg hz.not_gt,hb_neg hb] at h1
    have h2 := mul_le_mul_of_nonneg_left (hcg n hn) (mul_nonneg he.le (sq_nonneg (P n)))
    have h3 := mul_le_mul_of_nonneg_left (hcf (n+1) (by omega))
      (mul_nonneg he.le (sq_nonneg (P (n+1))))
    have ha1 := pow_le_pow_left₀ (hp (n+1)).le (hp_mono n hn) 2
    have ha2 := pow_le_pow_left₀ (hp (n+2)).le ((hp_mono (n+1) (by omega)).trans (hp_mono n hn)) 2
    have h4 := mul_le_mul_of_nonneg_left ha1 (mul_pos he hB).le
    have h5 := mul_le_mul_of_nonneg_left ha2 hK.le
    have h6 := mul_le_mul_of_nonneg_left (hR n hn).1 (mul_pos he hγ).le
    have h7 := mul_lt_mul_of_pos_right (hsmallP n hn) (hp n)
    have h8 := no_reserve (n+2) (by omega)
    unfold R at h8
    linarith only [hp0,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  refine eventually_atTop.mpr ⟨T+1,fun n hn => ?_⟩
  have hzp : 0 < z n := by
    by_cases h : 0 < b n
    · exact hallpos n (by omega) h
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=j+1 := ⟨n-1,by omega⟩
      have hpos : 0 < b j := by have := hsign j (by omega);tauto
      exact no_cross j (by omega) (hallpos j (by omega) hpos) h
  rw [hM n (by omega),if_pos hzp]

attribute [local instance] netHaar in
theorem ae_active_zero_confined {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      normal (insert t (live L U)) t = 0 →
      (2-limitQ η U)^2 ≤ 8*η := by
  filter_upwards [no_frozen_endpoint he] with S hf U hv hE t ht huniq h0
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hplain := hv.2.2.2.2.2.1
  have hqu : limitQ η U < 2 := by linarith only [hv.2.2.2.2.2.2.1]
  have hsmall : η/2 < 1/((256:ℝ)*L^2) := by
    have hconstant : ηA/2 < 1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [he',hconstant]
  have hql := hsmall.trans hplain
  have ho : label t * normal (live L U) t < 0 := by
    have ht' : t ∉ live L U := by rw [mem_live,ht]; exact lt_irrefl _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le t
    have hx : 0 < ip (x t) (x t) := by unfold ip x; positivity
    have hh := switch_normal ht'
    rw [h0,mul_zero] at hh
    linarith only [hh,mul_pos (show 0 < weight eps t / 2 by positivity) hx]
  by_contra! hbad
  have hcut : η/2 < (2-limitQ η U)^2/16 := by linarith
  have contract := physical_ratio_contract he he' hy ha0 ha hu hv.2.1 hql hqu hcut
  obtain ⟨l,r,hl,hr,hlr⟩ := physical_ratio_bound he he' hy ha0 ha hu hv.2.1 hql hqu
  have hfixed := active_zero_fixed_of_contract he hy ha0 ha hu hv.2.1 ht huniq ho h0
    (show 1 - (2-limitQ η U)/2 < 1 by linarith) (by linarith [hql]) hl
    ((hlr.and contract).mono fun n hn => ⟨hn.1.1,hn.2.le⟩)
  obtain ⟨i,_,hi⟩ := hv.2.2.2.2.2.2.2.2 hE
  exact hf U ha hu ⟨i,hi⟩ ⟨_,hfixed⟩

#print axioms active_zero_fixed_of_contract
#print axioms ae_active_zero_confined
end MAIS.CoinLine.Parity.SingleTail
