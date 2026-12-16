import ParitySingleSharp

/-! Uniformly contracting physical steps with same-sign nonzero
normal slopes have no nonperiodic one-tie tail. This does not assume
anything about the two-mask spectral splitting. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Filter Real Mixed MeasureTheory
open scoped Topology
attribute [local irreducible] live

def PhaseMasks (Y : ℕ → State) : Prop :=
  ∃ M : Finset Site × Finset Site, ∀ᶠ n in atTop,
    live L (u (Y (2*n))) = M.1 ∧ live L (u (Y (2*n+1))) = M.2

theorem phaseMasks_of_period {Y : ℕ → State}
    (h : ∀ᶠ n in atTop, live L (u (Y (n+2))) = live L (u (Y n))) : PhaseMasks Y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hs (d k : ℕ) (hk : N≤k) : live L (u (Y (2*k+d))) = live L (u (Y (2*N+d))) := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [show 2*(k+1)+d=2*k+d+2 by omega,hN (2*k+d) (by omega)]
      exact ih
  refine ⟨(live L (u (Y (2*N))), live L (u (Y (2*N+1)))),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨hs 0 n hn, hs 1 n hn⟩

theorem same_sign_phaseMasks_of_contract {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t = 0) (huniq : ∀ i, i ≠ t → g U i ≠ 0)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0)
    {s θ : ℝ} (hs : s=1 ∨ s=-1) (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (ho : 0 < s*(label t*normal (live L U) t))
    (hi : 0 < s*(label t*normal (insert t (live L U)) t))
    (hc : ∀ᶠ n in atTop, rate Y n ≤ θ) : PhaseMasks Y := by
  classical
  let F := live L U
  let G := insert t F
  let Up := if s=1 then G else F
  let Dn := if s=1 then F else G
  let z (n : ℕ) := s*g (u (Y n)) t
  let b (n : ℕ) := signedRead t (Y n)
  let P (n : ℕ) := amplitude Y n
  let D (M : Finset Site) := s*(label t*normal M t)
  have hs0 : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsabs : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  have hz0 (n : ℕ) : z n ≠ 0 := mul_ne_zero hs0 (hclean n)
  have hp (n : ℕ) : 0 < P n := abs_pos.mpr (ha0 n)
  have hb0 (n : ℕ) : b n ≠ 0 := signedRead_ne t (ha0 n)
  have hzlim : Tendsto z atTop (𝓝 0) := by
    unfold z
    have ht' := (g_limit hu t).const_mul s
    simpa only [ht,mul_zero] using ht'
  have hplim : Tendsto P atTop (𝓝 0) := by simpa [P,amplitude] using ha.abs
  have hbp (n : ℕ) (hp0 : 0 < b n) : b n = P n := by
    change signedRead t (Y n) = |a (Y n)|
    rw [←abs_signedRead t (Y n),abs_of_pos hp0]
  have hbn (n : ℕ) (hp0 : ¬ 0 < b n) : b n = -P n := by
    have h := lt_of_le_of_ne (le_of_not_gt hp0) (hb0 n)
    change signedRead t (Y n) = -|a (Y n)|
    rw [←abs_signedRead t (Y n),abs_of_neg h,neg_neg]
  have hM : ∀ᶠ n in atTop, live L (u (Y n)) = if 0 < z n then Up else Dn := by
    filter_upwards [eventual_mask_eq hu ht huniq] with n hn
    rcases hs with rfl|rfl
    · simpa [z,F,G,Up,Dn] using hn
    · simp only [z,F,G,Up,Dn,show ¬(-1:ℝ)=1 by norm_num,if_false,neg_one_mul,neg_pos]
      rcases lt_or_gt_of_ne (hclean n) with h|h <;> simp [hn,h,h.not_gt]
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
  let K := min (D F) (D G)
  have hK : 0 < K := lt_min ho hi
  have hsmall : 0 < K*(1-θ)/(4*B) := div_pos (mul_pos hK (sub_pos.mpr hθ)) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (hM.and ((oriented_alternates ha0 hAlt t).and
      (hc.and ((htail F (.inl rfl)).and ((htail G (.inr rfl)).and
        (hplim.eventually (gt_mem_nhds hsmall)))))))
  have hside (n : ℕ) (hn : T ≤ n) := (hT n hn).1
  have hsign (n : ℕ) (hn : T ≤ n) : 0 < b (n+1) ↔ ¬0 < b n := (hT n hn).2.1
  have hR (n : ℕ) (hn : T ≤ n) : P (n+1) ≤ θ*P n :=
    (div_le_iff₀ (hp n)).mp (hT n hn).2.2.1
  have hsmallP (n : ℕ) (hn : T ≤ n) : 4*B*P n < K*(1-θ) := by
    have := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp (hT n hn).2.2.2.2.2
    nlinarith only [this]
  have hpmono (n : ℕ) (hn : T ≤ n) : P (n+1) ≤ P n :=
    (hR n hn).trans (mul_lt_of_lt_one_left (hp n) hθ).le
  have hshape (q : ℝ) (hq : q=1 ∨ q=-1) (n : ℕ) (hn : T≤n) (hz : 0 < q*z n) :
      live L (u (Y n)) = if q=1 then Up else Dn := by
    rw [hside n hn]
    rcases hq with rfl|rfl
    · simp only [one_mul] at hz
      simp [hz]
    · have hneg : z n < 0 := by simpa using hz
      simp [hneg.not_gt,show (-1:ℝ) ≠ 1 by norm_num]
  have hbshape (q : ℝ) (hq : q=1 ∨ q=-1) (n : ℕ) (hn : T≤n) (hb : 0 < q*b n) :
      b n = q*P n ∧ b (n+1) = -q*P (n+1) ∧ 0 < q*b (n+2) := by
    have h0 := hsign n hn
    have h1 := hsign (n+1) (by omega)
    rcases hq with rfl|rfl
    · simp only [one_mul] at hb
      simp only [one_mul,neg_mul,one_mul]
      exact ⟨hbp n hb,hbn (n+1) (by tauto),by tauto⟩
    · have hbn0 : b n < 0 := by simpa using hb
      have hp' : 0 < b (n+1) := h0.mpr hbn0.not_gt
      have hn' : ¬ 0 < b (n+2) := fun h => (h1.mp h) hp'
      simp only [neg_one_mul,neg_neg,one_mul]
      exact ⟨hbn n hbn0.not_gt,hbp (n+1) hp',
        neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn') (hb0 (n+2)))⟩
  have hzstep (n : ℕ) {M : Finset Site} (hm : live L (u (Y n)) = M) :
      z (n+1)-z n = η*b n*D M-η*P n^2*s*correction M t (Y n) := by
    have hh := oriented_gate_step η (Y n) t
    dsimp only at hh
    rw [hm,←hy n,←sq_abs (a (Y n))] at hh
    unfold z b P amplitude D
    linear_combination s*hh
  have hKG (M : Finset Site) (hM : M=F ∨ M=G) : K ≤ D M := by
    rcases hM with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have Uor (M : Finset Site) (q : ℝ) (hM : M = if q=1 then Up else Dn) : M=F ∨ M=G := by
    rw [hM]
    by_cases h : q=1 <;> by_cases h' : s=1 <;> simp [h,h',Up,Dn]
  have hCost (n : ℕ) (hn : T ≤ n) {M : Finset Site} (hM : M=F ∨ M=G) {q : ℝ} (hq : |q|=1) :
      q*s*correction M t (Y n) ≤ B := by
    have hh : |q*s*correction M t (Y n)| = correction M t (Y n) := by
      rw [abs_mul,abs_mul,hq,hsabs,one_mul,abs_of_nonneg (correction_nonneg M t (Y n)),one_mul]
    apply (le_abs_self _).trans
    rw [hh]
    rcases hM with rfl|rfl
    · exact (hT n hn).2.2.2.1
    · exact (hT n hn).2.2.2.2.1
  have drift (n : ℕ) (hn : T≤n) (q : ℝ) (hq : q=1 ∨ q=-1)
      (hread : 0 < q*b n) (hgate : 0 < q*z n) :
      0 < q*b (n+2) ∧ q*z n < q*z (n+2) := by
    let M := if q=1 then Up else Dn
    have hM0 : M=F ∨ M=G := Uor M q rfl
    have h0 : live L (u (Y n)) = M := hshape q hq n hn hgate
    have hstep0 := hzstep n h0
    obtain ⟨hread0,hread1,hread2⟩ := hbshape q hq n hn hread
    have hq2 : q*q=1 := by rcases hq with rfl|rfl <;> norm_num
    have hqa : |q|=1 := by rcases hq with rfl|rfl <;> norm_num
    have hc0 := hCost n hn hM0 hqa
    have hc1 := hCost (n+1) (by omega) hM0 hqa
    have hk := hKG M hM0
    have hθκ : 0 < 1-θ := sub_pos.mpr hθ
    have hκP : 0 < (1-θ)*P n := mul_pos hθκ (hp n)
    have hsmall0 := mul_lt_mul_of_pos_right (hsmallP n hn) (hp n)
    have hKG' := mul_le_mul_of_nonneg_right hk hκP.le
    have hKG'' := mul_le_mul_of_nonneg_right hk (hp n).le
    have hθK := mul_nonneg (mul_nonneg hθ0 hK.le) (hp n).le
    have hCost0 := mul_le_mul_of_nonneg_left hc0 (sq_nonneg (P n))
    have hCost1 := mul_le_mul_of_nonneg_left hc1 (sq_nonneg (P (n+1)))
    have hCmid := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hp (n+1)).le (hpmono n hn) 2) hB.le
    have hBsq : 0 ≤ B*P n^2 := mul_nonneg hB.le (sq_nonneg _)
    have hstep0' : q*z (n+1)-q*z n = η*(P n*D M-P n^2*(q*s*correction M t (Y n))) := by
      rw [hread0] at hstep0
      linear_combination q*hstep0+η*P n*D M*hq2
    have hdiff0 : 0 < P n*D M-P n^2*(q*s*correction M t (Y n)) := by
      linarith only [hKG'',hθK,hCost0,hsmall0,hBsq]
    have hmid : 0 < q*z (n+1) := by linarith only [hgate,hstep0',mul_pos he hdiff0]
    have hstep1 := hzstep (n+1) (hshape q hq (n+1) (by omega) hmid)
    have hsum : q*z (n+2)-q*z n =
        η*((P n-P (n+1))*D M -
          (P n^2*(q*s*correction M t (Y n))+P (n+1)^2*(q*s*correction M t (Y (n+1))))) := by
      change z (n+1+1)-z (n+1) = η*b (n+1)*D M-η*P (n+1)^2*s*correction M t (Y (n+1)) at hstep1
      rw [hread1] at hstep1
      linear_combination hstep0' + q*hstep1-η*P (n+1)*D M*hq2
    have hDP := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hpmono n hn))
    have hD0 := mul_le_mul_of_nonneg_left (show (1-θ)*P n ≤ P n-P (n+1) by
      linarith only [hR n hn]) hK.le
    have hdiff : 0 < (P n-P (n+1))*D M -
        (P n^2*(q*s*correction M t (Y n))+P (n+1)^2*(q*s*correction M t (Y (n+1)))) := by
      linarith only [hDP,hD0,hCost0,hCost1,hCmid,hsmall0,hBsq]
    exact ⟨hread2,by linarith only [hsum,mul_pos he hdiff]⟩
  have positive_off (n : ℕ) (hn : T≤n) (hb : 0 < b n) : z n < 0 := by
    by_contra! h
    have hz := lt_of_le_of_ne h (hz0 n).symm
    have H (k : ℕ) : 0 < b (n+2*k) ∧ z n ≤ z (n+2*k) := by
      induction k with
      | zero => simp [hb]
      | succ k ih =>
        obtain ⟨hr,hm⟩ := drift (n+2*k) (by omega) 1 (.inl rfl) (by simpa using ih.1)
          (by simpa using hz.trans_le ih.2)
        rw [show n+2*(k+1)=n+2*k+2 by omega]
        simp only [one_mul] at hr hm
        exact ⟨hr,ih.2.trans hm.le⟩
    have ht := hzlim.comp (show Tendsto (fun k : ℕ => n+2*k) atTop atTop by
      simpa only [add_comm n] using parity_time n)
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hz)).exists
    exact hk.not_ge (H k).2
  apply phaseMasks_of_period
  by_cases H : ∃ n ≥ T, b n < 0 ∧ z n < 0
  · obtain ⟨n,hn,hb,hz⟩ := H
    have H (k : ℕ) : b (n+2*k) < 0 ∧ z (n+2*k) < 0 := by
      induction k with
      | zero => simpa using And.intro hb hz
      | succ k ih =>
        obtain ⟨h1,h2⟩ := drift (n+2*k) (by omega) (-1) (.inr rfl)
          (by simpa using ih.1) (by simpa using ih.2)
        rw [show n+2*(k+1)=n+2*k+2 by omega]
        constructor
        · simpa using h1
        · simp only [neg_one_mul,neg_lt_neg_iff] at h2
          exact h2.trans ih.2
    have hAll (j : ℕ) (hj : n≤j) : z j < 0 := by
      obtain ⟨k,hk⟩ : ∃ k : ℕ, j=n+2*k ∨ j=n+2*k+1 := ⟨(j-n)/2,by omega⟩
      rcases hk with rfl|rfl
      · exact (H k).2
      · exact positive_off _ (by omega) ((hsign (n+2*k) (by omega)).mpr (H k).1.not_gt)
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [hside j (by omega),hside (j+2) (by omega),if_neg (hAll j hj).not_gt,if_neg (hAll _ (by omega)).not_gt]
  · push Not at H
    have hzsign (n : ℕ) (hn : T≤n) : (0 < z n) ↔ ¬ 0 < b n := by
      rcases lt_or_gt_of_ne (hb0 n) with h|h
      · exact iff_of_true (lt_of_le_of_ne (H n hn h) (hz0 n).symm) h.not_gt
      · exact iff_of_false (positive_off n hn h).not_gt (not_not.mpr h)
    filter_upwards [eventually_ge_atTop T] with n hn
    have hsg : (0 < b (n+2)) ↔ 0 < b n := by rw [hsign (n+1) (by omega),hsign n hn,not_not]
    simp only [hside n hn,hside (n+2) (by omega),hzsign n hn,hzsign (n+2) (by omega),hsg]

attribute [local instance] netHaar in
theorem ae_same_nonperiodic_confined {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      ((0 < normal (live L U) t ∧ 0 < normal (insert t (live L U)) t) ∨
        (normal (live L U) t < 0 ∧ normal (insert t (live L U)) t < 0)) →
      ((2-limitQ η U)^2 ≤ 16000000*η^2 ∨ PhaseMasks (fun n => Z η n S)) := by
  filter_upwards [clean_training_readouts η] with S hclean U hv t ht huniq hs
  by_cases hh : (2-limitQ η U)^2 ≤ 16000000*η^2
  · exact Or.inl hh
  apply Or.inr
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hAlt := hv.2.1
  have hplain := hv.2.2.2.2.2.1
  have hqu : limitQ η U < 2 := by linarith only [hv.2.2.2.2.2.2.1]
  have hsmall : η/2 < 1/((256:ℝ)*L^2) := by
    have hconstant : ηA/2 < 1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [he',hconstant]
  have hql := hsmall.trans hplain
  have hcut : 1000000*η^2 < (2-limitQ η U)^2/16 := by linarith only [lt_of_not_ge hh]
  have hC := (physical_ratio_contract_sharp he he' hy ha0 ha hu hAlt hql hqu hcut).mono
    (fun _ h => h.le)
  have hL : label t = 1 ∨ label t = -1 := by unfold label;split <;> simp
  have hlabelsame : ∃ s : ℝ, (s=1 ∨ s=-1) ∧ 0 < s*(label t*normal (live L U) t) ∧
      0 < s*(label t*normal (insert t (live L U)) t) := by
    rcases hL with h|h <;> rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨1,.inl rfl,by simpa [h] using h1,by simpa [h] using h2⟩
    · exact ⟨-1,.inr rfl,by simpa [h] using h1,by simpa [h] using h2⟩
    · exact ⟨-1,.inr rfl,by simpa [h] using h1,by simpa [h] using h2⟩
    · exact ⟨1,.inl rfl,by simpa [h] using h1,by simpa [h] using h2⟩
  obtain ⟨s,hs,hF,hG⟩ := hlabelsame
  exact same_sign_phaseMasks_of_contract he hy ha0 ha hu hAlt ht huniq (fun n => hclean n t)
    hs (show 1-(2-limitQ η U)/2 < 1 by linarith only [hqu])
    (by linarith only [he,hql]) hF hG hC

#print axioms same_sign_phaseMasks_of_contract
#print axioms ae_same_nonperiodic_confined
end MAIS.CoinLine.Parity.SingleTail
