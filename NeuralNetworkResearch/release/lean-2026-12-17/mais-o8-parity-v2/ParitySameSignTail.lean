import ParitySameSignGate

/-! No late 11/00 alternation under actual near-neutral dynamics. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Filter Finset Real
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 1200000

theorem near_same_start_latch {η ζ A B e : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t=0) (huniq : ∀ i, i ≠ t → g U i ≠ 0)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0) (hζ : ζ=1 ∨ ζ = -1)
    (hc₀ : 0 < orientedSlope ζ t (orientedMask U t ζ false))
    (hc₁ : 0 < orientedSlope ζ t (orientedMask U t ζ true))
    (hsep : orientedSlope ζ t (orientedMask U t ζ false) <
      A*orientedSlope ζ t (orientedMask U t ζ true))
    (hA : 0 < A) (hB : B < 1) (hAB : 8*e ≤ B-A) (he' : 0 < e)
    (hsmall : 10*e ≤ 1-B^2) (hη : 1000000*η^2 ≤ e)
    (hκ₀ : 0 < 2-limitQ η U) (hκ₁ : 2-limitQ η U ≤ e) :
    ∃ j, (∀ n, 0 < signedRead t (Y (plusPhase j n))) ∧
      ((∀ᶠ n in atTop, live L (u (Y n)) = orientedMask U t ζ true) ∨
       ∀ᶠ n in atTop, live L (u (Y (plusPhase j n))) = orientedMask U t ζ false) := by
  let κ := 2-limitQ η U
  let ξ := κ*(1-B^2)/16
  have hB₀ : 0 < B := by linarith only [hA,hAB,he']
  have hBs : B^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hB) (show 0 < 1+B by positivity)]
  have hξ : 0 < ξ := div_pos (mul_pos hκ₀ (sub_pos.mpr hBs)) (by norm_num)
  have hκ : Tendsto (ratioK η Y) atTop (𝓝 κ) := (curvature_limit η ha hu).const_sub 2
  have hK : ∀ᶠ n in atTop, 0 < ratioK η Y n ∧ ratioK η Y n ≤ 2*e ∧
      ratioK η Y n ≤ κ+ξ ∧ κ-ξ ≤ ratioK η Y n := by
    have ht₁ : 0 < κ := hκ₀
    have ht₂ : κ < 2*e := by change κ ≤ e at hκ₁; linarith only [hκ₁,he']
    filter_upwards [hκ.eventually (Ioo_mem_nhds ht₁ ht₂),
      hκ.eventually (Ioo_mem_nhds (show κ-ξ<κ by linarith) (show κ<κ+ξ by linarith))]
      with n hn hm
    exact ⟨hn.1,hn.2.le,hm.2.le,hm.1.le⟩
  have hC : ∀ᶠ n in atTop, 1-3*e ≤ ratioB η Y n ∧ ratioB η Y n ≤ 1+e := by
    filter_upwards [two_step_ratios_sharp he hy ha0 hAlt,hK] with n hn hk
    change |ratioB η Y n - (curvature η (Y n)-1)| ≤ 1000000*η^2 at hn
    have HH := abs_le.mp hn
    rcases hk with ⟨h,k,_,_⟩
    unfold ratioK at h k
    exact ⟨by linarith only [HH.1,k,hη],by linarith only [HH.2,h,hη]⟩
  have hR (n : ℕ) : 0 < rate Y n := div_pos (abs_pos.mpr (ha0 _)) (abs_pos.mpr (ha0 _))
  let z (n : ℕ) := orientGate ζ t (Y n)
  let M := orientedMask U t ζ true
  have hz := physical_entry_and_keep he hy ha0 ha hu hAlt ht huniq hclean hζ hc₀ hc₁ hsep hB
  have hM := orient_mask_tail hu ht huniq hclean hζ
  have hD := ratioB_smooth_tame hy ha0 hAlt ha hu M (show 0 < ξ/2 by positivity)
  have latch : ∀ᶠ n in atTop, 0 < signedRead t (Y n) →
      ((¬ 0< z n → 0< z (n+2) → rate Y (n+2) ≤ B) ∧
       (0< z n → rate Y n ≤ B → 0< z (n+2) ∧ rate Y (n+2) ≤ B)) := by
    filter_upwards [hz,hM,to_late_shift hM 1,to_late_shift hM 2,hD,to_late_shift hD 1,
      to_late_shift hK 1,to_late_shift hK 2,hC,to_late_shift hC 1]
      with n hn hm₀ hm₁ hm₂ hd₀ hd₁ hk₁ hk₂ hb₀ hb₁ hp
    obtain ⟨hinc,_,hEntry,hKeep⟩ := hn hp
    have hV (hR₀ : rate Y n ≤ B) : 1-5*e ≤ spanP Y n ∧ spanP Y n ≤ 2 := by
      have hr := hR n
      have hr1 : rate Y n ≤ 1 := hR₀.trans hB.le
      have hprod := mul_le_mul hk₁.2.1 hr1 hr.le (by positivity : 0 ≤ 2*e)
      have hb2 : e ≤ 1 := by linarith only [hsmall,sq_nonneg B]
      exact ⟨by linarith only [span_pair₀ η Y n,hprod,hb₀.1],
        by linarith only [span_pair₀ η Y n,hb₀.2,hb2,mul_nonneg hk₁.1.le hr.le]⟩
    refine ⟨fun h₀ h₂ => ?_,fun h₀ hR₀ => ?_⟩
    · have hrA := (hEntry h₀ h₂).le
      have hrAB : rate Y n ≤ B := hrA.trans (by linarith only [hAB,he'])
      exact after_entry (hR n) (spanP_pos ha0 n) hk₂.1.le hrA hB.le hAB he'.le
        (hV hrAB).1 (by linarith only [hb₁.2,he']) (span_pair₁ η Y n)
    · have h₂ := hKeep h₀ hR₀
      have h₁ := h₀.trans hinc
      have f₀ : live L (u (Y n)) = M := by simpa [M,z,h₀] using hm₀
      have f₁ : live L (u (Y (n+1))) = M := by simpa [M,z,h₁] using hm₁
      have f₂ : live L (u (Y (n+2))) = M := by simpa [M,z,h₂] using hm₂
      have hdiff : ratioB η Y (n+1)-ratioB η Y n ≤ ξ := by
        have H₀ := abs_lt.mp (hd₀ f₀ f₁)
        have H₁ := abs_lt.mp (hd₁ f₁ (by simpa only [Nat.add_assoc] using f₂))
        linarith only [H₀.1,H₁.2]
      have hGap : 4*ξ ≤ κ*(spanP Y n-B^2) := by
        have hp' : (1-B^2)/4 ≤ spanP Y n-B^2 := by linarith only [(hV hR₀).1,hsmall,hBs]
        calc
          4*ξ = κ*((1-B^2)/4) := by unfold ξ;ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp' hκ₀.le
      exact ⟨h₂,(smooth_pair_ratio (hR n) hR₀ hB.le (spanP_pos ha0 n) (hV hR₀).2
        hκ₀ hξ.le hGap hk₁.2.2.1 hk₂.2.2.2 hdiff (span_pair₀ η Y n)
        (span_pair₁ η Y n)).trans hR₀⟩
  obtain ⟨j,hj⟩ := choose_positive_phase (t:=t) ha0 hAlt
  refine ⟨j,fun n => (hj n).1,?_⟩
  have hJ := (plusPhase_tendsto j).eventually latch
  have hEnter : ∀ᶠ n in atTop, ¬ 0< z (plusPhase j n) → 0< z (plusPhase j (n+1)) →
      rate Y (plusPhase j (n+1)) ≤ B := by
    filter_upwards [hJ] with n h
    rw [plusPhase_step]
    exact (h (hj n).1).1
  have hKeep : ∀ᶠ n in atTop, 0< z (plusPhase j n) → rate Y (plusPhase j n) ≤ B →
      0< z (plusPhase j (n+1)) ∧ rate Y (plusPhase j (n+1)) ≤ B := by
    filter_upwards [hJ] with n h
    rw [plusPhase_step]
    exact (h (hj n).1).2
  rcases eventual_phase_latch (fun n => 0<z (plusPhase j n)) _ hEnter hKeep with h|h
  · left
    have hu0 := (plusPhase_tendsto j).eventually hM
    have hu1 := (plusPhase_tendsto j).eventually (to_late_shift hM 1)
    have hp0 := (plusPhase_tendsto j).eventually hz
    have hBoth : ∀ᶠ n in atTop, live L (u (Y (plusPhase j n))) = M ∧
        live L (u (Y (plusPhase j n+1))) = M := by
      filter_upwards [h,hu0,hu1,hp0] with n hn hm₀ hm₁ hg
      have hn' := hn.trans (hg (hj n).1).1
      exact ⟨by simpa [M,z,hn] using hm₀,by simpa [M,z,hn'] using hm₁⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hBoth
    refine eventually_atTop.mpr ⟨j+2*N,fun n hn => ?_⟩
    let k := (n-j)/2
    have hk : N ≤ k := by unfold k;omega
    have hEither : n=plusPhase j k ∨ n=plusPhase j k+1 := by unfold plusPhase k;omega
    rcases hEither with hEq|hEq
    · rw [hEq]; exact (hN k hk).1
    · rw [hEq]; exact (hN k hk).2
  · right
    filter_upwards [h,(plusPhase_tendsto j).eventually hM] with n hn hm
    simpa [z,hn] using hm

#print axioms near_same_start_latch
end MAIS.CoinLine.Parity.SingleTail

