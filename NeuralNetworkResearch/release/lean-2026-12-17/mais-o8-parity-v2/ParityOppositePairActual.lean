import ParityOppositePairBridge

/-! The negative-frequency barrier instantiated for the original dynamics,
with both limiting mask exponents strictly negative. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Filter Real MeasureTheory
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem actual_opposite_positive_imbalance {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (he' : η ≤ ηA) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (hb : balanced U) (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0)
    (hHne : commonTangent (live L U) t ≠ 0)
    (ho : label t*normal (live L U) t<0) (hi : 0<label t*normal (insert t (live L U)) t)
    (hwide : η^2*max (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U))))
      < 2*(2-limitQ η U)) :
    ∀ᶠ n in atTop, 0<signedRead t (Y n) → 0<pairImbalance (amplitude Y) n := by
  classical
  let F := live L U
  let G := insert t F
  let H := commonTangent F t
  let Q := limitQ η U
  let κ := 2-Q
  let K := max (size (gradient0 F)) (size (gradient0 G))
  let m := 2*κ-η^2*K
  let P := amplitude Y
  let D := pairImbalance P
  let σ := label t
  let X n := σ*dot H (u (Y n))
  let J n := curvature η (Y n)-Q
  have hσ : σ^2=1 := by unfold σ; rw [←sq_abs,abs_label,one_pow]
  have hκ : 0<κ := by unfold κ Q; linarith
  have hκ1 : κ<1 := by unfold κ Q; linarith
  have hm : 0<m := sub_pos.mpr hwide
  have hF : t ∉ F := by change t ∉ live L U; rw [mem_live,ht]; exact lt_irrefl _
  have hP (n : ℕ) : 0<P n := abs_pos.mpr (ha0 n)
  have hH0 : dot H U=0 := by
    unfold H commonTangent
    rw [dot_sub_left,dot_smul_left,gradient_radial (admits_live U) hb,dot_head_gate,ht,mul_zero,sub_zero]
  have hcont : Continuous (dot H) := by unfold dot; fun_prop
  have hX : Tendsto X atTop (𝓝 0) := by
    simpa only [X,hH0,mul_zero] using ((hcont.tendsto U).comp hu).const_mul σ
  have hv : 0<η*size H := mul_pos he (size_positive hHne)
  obtain ⟨l,B,hl,hB,hRates⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  have hr : ∀ᶠ n in atTop, |rate Y n|≤B := by
    filter_upwards [hRates] with n hn
    rw [abs_of_pos (hl.trans_le hn.1)]
    exact hn.2
  have r_id (n : ℕ) : rate Y n*P n=P (n+1) := div_mul_cancel₀ _ (hP n).ne'
  let rate2 n := P (n+2)/P n
  have r2_id (n : ℕ) : rate2 n*P n=P (n+2) := div_mul_cancel₀ _ (hP n).ne'
  have shift (j : ℕ) : Tendsto (fun n : ℕ => n+j) atTop atTop := (tendsto_add_atTop_iff_nat j).mpr (tendsto_id (x:=atTop))
  have hr2 : ∀ᶠ n in atTop, P (n+2)≤B^2*P n := by
    filter_upwards [hRates,(shift 1).eventually hRates] with n hn hn1
    have h := mul_le_mul_of_nonneg_right hn.2 (hP n).le
    have h1 := mul_le_mul_of_nonneg_right hn1.2 (hP (n+1)).le
    rw [r_id] at h h1
    exact h1.trans (by nlinarith only [mul_le_mul_of_nonneg_left h hB.le])
  have hrate2 : ∀ᶠ n in atTop, |rate2 n|≤B^2 := by
    filter_upwards [hr2] with n hn
    unfold rate2
    rw [abs_of_pos (div_pos (hP _) (hP _))]
    exact (div_le_iff₀ (hP n)).mpr hn
  have hJ : Tendsto J atTop (𝓝 0) := by
    simpa only [J,Q,sub_self] using (curvature_limit η ha hu).sub_const Q
  have hQ2 : ∀ᶠ n in atTop, curvature η (Y n)<2 :=
    (curvature_limit η ha hu).eventually (gt_mem_nhds hqu)
  have hJ2 := bounded_mul_tends_zero hrate2 (hJ.comp (shift 2))
  let AE (M : Finset Site) (n : ℕ) :=
    J n+rate Y n*J (n+1)+η^2*(dot (gradient0 M) (gradient (Y n) M)-size (gradient0 M))
  have hAE (M : Finset Site) : Tendsto (AE M) atTop (𝓝 0) := by
    have hl1 := bounded_mul_tends_zero hr (hJ.comp (shift 1))
    have hl2 := (grad_proj_error_limit ha hu M).const_mul (η^2)
    simpa only [AE,add_zero,mul_zero,Function.comp_apply,id_eq] using (hJ.add hl1).add hl2
  let E (M : Finset Site) n := pairGradError M (Y n) (Y (n+1))
  have hBias (I : Hidden) (s : ℝ) {e : ℝ} (he0 : 0<e) :
      ∀ᶠ n in atTop, ∀ M, (M=F ∨ M=G) → |s*dot I (E M n)|<e := by
    have lim (M : Finset Site) : Tendsto (fun n => |s*dot I (E M n)|) atTop (𝓝 0) := by
      simpa only [E,mul_zero,abs_zero] using ((pair_projection_error_limit ha hu hr I M).const_mul s).abs
    filter_upwards [(lim F).eventually (gt_mem_nhds he0),(lim G).eventually (gt_mem_nhds he0)] with n h0 h1
    rintro M (rfl|rfl)
    · exact h0
    · exact h1
  have hlayer (M : Finset Site) (hM : M=F ∨ M=G) : size (gradient0 M)≤K := by
    rcases hM with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hc0 (I M : Finset Site) (hI : I=F ∨ I=G) (hM : M=F ∨ M=G) :
      -K≤dot (gradient0 I) (gradient0 M) := by
    exact (neg_le_neg (max_le (hlayer I hI) (hlayer M hM))).trans (dot_min_size ..)
  have hMasks := eventual_mask_eq hu ht huniq
  have hPre := opposite_pair_mask he hy ha hu ht huniq ho hi
  have hSigns := oriented_alternates ha0 hAlt t
  apply fail_negative_pair hκ hκ1 hm (pow_pos hB 2) hv hP hX
  intro e hes
  have he8 : 0<e/8 := by positivity
  have hAE' (M : Finset Site) := (hAE M).abs.eventually
    (by simpa only [abs_zero] using gt_mem_nhds he8 : ∀ᶠ x in 𝓝 |(0:ℝ)|, x<e/8)
  have hJ' := hJ.abs.eventually (by simpa only [abs_zero] using gt_mem_nhds he8 : ∀ᶠ x in 𝓝 |(0:ℝ)|, x<e/8)
  have hJ2' := hJ2.abs.eventually (by simpa only [abs_zero] using gt_mem_nhds he8 : ∀ᶠ x in 𝓝 |(0:ℝ)|, x<e/8)
  filter_upwards [hMasks,(shift 2).eventually hMasks,hPre,hSigns,(shift 1).eventually hSigns,
    (shift 2).eventually hSigns,hQ2,hr2,hAE' F,hAE' G,hJ',hJ2',
    hBias (gradient0 F) (η^2) he8,hBias (gradient0 G) (η^2) he8,hBias H η he8]
    with n hn hn2 hpMs hs0 hs1 hs2 hQn hR2 heF heG hJ0 hJ2n eF eG eH
  intro hg
  have hb1 : ¬0<signedRead t (Y (n+1)) := fun ht1 => (hs0.mp ht1) hg
  have hb2 : 0<signedRead t (Y (n+2)) := hs1.mpr hb1
  have hb3 : ¬0<signedRead t (Y (n+3)) := fun ht3 => (hs2.mp ht3) hb2
  have hbneg {j : ℕ} (hh : ¬0<signedRead t (Y j)) : signedRead t (Y j)<0 :=
    lt_of_le_of_ne (le_of_not_gt hh) (signedRead_ne t (ha0 _))
  let M := live L (u (Y n))
  have hM : M=F ∨ M=G := by
    change M = if 0<g (u (Y n)) t then G else F at hn
    split at hn
    · exact .inr hn
    · exact .inl hn
  have hWmask : live L (u (Y (n+1))) = M := hpMs hg
  let ell := η^2*size (gradient0 M)-2*κ
  have hell : ell≤-m := by
    unfold ell m
    nlinarith only [mul_le_mul_of_nonneg_left (hlayer M hM) (sq_nonneg η)]
  have hAE0 : |AE M n|<e/8 := by
    rcases hM with h|h
    · simpa only [h] using heF
    · simpa only [h] using heG
  have hAmperr : AE M n*P n =
      J n*P n+J (n+1)*P (n+1)+
        η^2*P n*(dot (gradient0 M) (gradient (Y n) M)-size (gradient0 M)) := by
    unfold AE
    linear_combination J (n+1)*r_id n
  have hamp0 := exact_pair_amplitudes (Q:=Q) hσ (hy n) (hy (n+1)) rfl hWmask
      (oriented_as_amplitude hg) (oriented_as_neg_amplitude (hbneg hb1)) (oriented_as_amplitude hb2)
  have hamp : P (n+2)=(1+ell)*P n+κ*D n+AE M n*P n := by
    rw [hAmperr]
    exact hamp0
  have hd0 := scalar_pair_readouts hσ (hy n) (oriented_as_amplitude hg) (oriented_as_neg_amplitude (hbneg hb1))
  have hx0 : X n≤σ*grad0 (Y n) := oriented_common_below hF hn ho hi
  have hDneg : D n≤0 → X n<0 := by
    intro hdn
    have hS := mul_le_mul_of_nonneg_left hx0 he.le
    change D n=(2-curvature η (Y n))*P n+η*σ*grad0 (Y n) at hd0
    by_contra! hx
    nlinarith only [hS,hd0,hdn,mul_pos (sub_pos.mpr hQn) (hP n),mul_nonneg he.le hx]
  obtain ⟨r,hr',hdPair⟩ := opposite_pair_drift (Q:=Q) hσ (hy n) (hy (n+1)) (hy (n+2))
    rfl hWmask (oriented_as_amplitude hg) (oriented_as_neg_amplitude (hbneg hb1))
    (oriented_as_amplitude hb2) (oriented_as_neg_amplitude (hbneg hb3)) (ha0 n) hn hn2 hF
  let c := η^2*dot (chordGrad F t r) (gradient0 M)
  have hc : -2*κ≤c := by
    have h0 := mul_le_mul_of_nonneg_left (hc0 F M (.inl rfl) hM) (sub_nonneg.mpr hr'.2)
    have h1 := mul_le_mul_of_nonneg_left (hc0 G M (.inr rfl) hM) hr'.1
    have h2 : -K≤ dot (chordGrad F t r) (gradient0 M) := by
      rw [dot_chordGrad]; nlinarith only [h0,h1]
    unfold c
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg η),hm]
  have hCh : η^2*dot (chordGrad F t r) (E M n)≤e/8 := by
    have h0 := mul_le_mul_of_nonneg_left (abs_lt.mp (eF M hM)).2.le (sub_nonneg.mpr hr'.2)
    have h1 := mul_le_mul_of_nonneg_left (abs_lt.mp (eG M hM)).2.le hr'.1
    rw [dot_chordGrad]
    nlinarith only [h0,h1]
  have hErrJ2 : -(e/8)*P n≤J (n+2)*P (n+2) := by
    have hh := mul_le_mul_of_nonneg_right (abs_lt.mp hJ2n).1.le (hP n).le
    change -(e/8)*P n≤(rate2 n*J (n+2))*P n at hh
    rw [mul_right_comm (rate2 n),r2_id] at hh
    exact hh.trans_eq (mul_comm ..)
  have hTang : dot H (gradient0 M)=size H := by
    rcases hM with hEq|hEq
    · rw [hEq]; exact tangent_dot_value F t
    · rw [hEq]; exact tangent_dot_insert F t hF
  have hx := exact_pair_hidden M (hy n) (hy (n+1)) rfl hWmask
    (oriented_as_amplitude hg) (oriented_as_neg_amplitude (hbneg hb1)) (ha0 n)
  have hx' := congrArg (dot H) hx
  simp only [dot_sub_right,dot_add_right,dot_smul_right,hTang] at hx'
  have hxstep : X (n+2)-X n=η*size H*D n+P n*(η*dot H (E M n)) := by
    change dot H (u (Y (n+2)))-dot H (u (Y n)) =
      (η*σ*D n)*size H+(η*σ*P n)*dot H (E M n) at hx'
    unfold X
    linear_combination σ*hx'+ (η*D n*size H+η*P n*dot H (E M n))*hσ
  refine ⟨hb2,hR2,hDneg,c,hc,?_,?_,?_⟩
  · change P (n+2) ≤ (1-m)*P n+κ*D n+e*P n
    nlinarith only [hamp,mul_le_mul_of_nonneg_right hell (hP n).le,
      mul_le_mul_of_nonneg_right (abs_lt.mp hAE0).2.le (hP n).le,mul_nonneg hes.le (hP n).le]
  · change D (n+2)≤(1+κ^2+c)*D n-κ*m*P n+e*P n
    change D (n+2)=(1+κ^2+c)*D n+κ*ell*P n+
      κ*(J n*P n+J (n+1)*P (n+1)+
        η^2*P n*(dot (gradient0 M) (gradient (Y n) M)-size (gradient0 M)))+
      J n*P n-J (n+2)*P (n+2)+η^2*P n*dot (chordGrad F t r) (E M n) at hdPair
    rw [←hAmperr] at hdPair
    have h1 := mul_le_mul_of_nonneg_left hell (mul_nonneg hκ.le (hP n).le)
    have h2 : κ*AE M n≤e/8 := (mul_le_mul_of_nonneg_left (abs_lt.mp hAE0).2.le hκ.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ1.le he8.le)
    have h3 := mul_le_mul_of_nonneg_right h2 (hP n).le
    have h4 := mul_le_mul_of_nonneg_right (abs_lt.mp hJ0).2.le (hP n).le
    have h5 := mul_le_mul_of_nonneg_right hCh (hP n).le
    nlinarith only [hdPair,h1,h3,h4,hErrJ2,h5,mul_nonneg hes.le (hP n).le]
  · change X (n+2)-X n≤η*size H*D n+e*P n
    nlinarith only [hxstep,mul_le_mul_of_nonneg_right (abs_lt.mp (eH M hM)).2.le (hP n).le,
      mul_nonneg hes.le (hP n).le]

#print axioms actual_opposite_positive_imbalance
end MAIS.CoinLine.Parity.SingleTail
