import ParitySameSignAxis

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Finset Filter SingleTail
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 1100000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {A B : Finset Site} {j : ℕ}

theorem Aligned.real_anchor (h : Aligned η Y U t A B j)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0) :
    ∃ trigger>0, ∀ᶠ n in atTop, mid Y j n=A → mid Y j (n+1)=B →
      trigger * P Y j n ≤ transverse Y U (transverseAxis A t) j n := by
  obtain ⟨lo,hi,hlo,hhi,hR⟩ := h.ratio
  let l := transverseAxis A t
  let d := (2-limitQ η U)/(4*η)
  let trigger := d*lo/2
  have hd : 0<d := div_pos (sub_pos.mpr h.hqu) (mul_pos (by norm_num) h.he)
  have ht : 0<trigger := by unfold trigger; positivity
  have hr : 0 < trigger/η := div_pos ht h.he
  have hCont : Continuous (fun x : Hidden=>label t*dot l x) := by unfold dot; fun_prop
  have hlim : Tendsto (fun k => label t*dot l (gradient (Y k) A)) atTop (𝓝 0) := by
    simpa only [l,h.axis_A,mul_zero] using (hCont.tendsto _).comp (gradient_limit h.ha h.hu A)
  refine ⟨trigger,ht,?_⟩
  filter_upwards [h.anchor_readout hclean,hR,(J_tendsto j).eventually (hlim.eventually (gt_mem_nhds hr)),
    h.pos,h.low] with n hA hRat hlim hpos hM hmid hmid'
  have hm := h.axis_above (V:=Y (J j n+1)) hmid
  have hBound := (mul_le_mul_of_nonneg_left hRat.1 hd.le).trans ((hA hmid hmid').trans hm)
  have hEq : dot l (u (Y (J j n+1))-U) =
      transverse Y U l j n+η*P Y j n*(label t*dot l (gradient (Y (J j n)) A)) := by
    rw [dot_sub_right,h.hy (J j n),hidden_step_gradient,show live L (u (Y (J j n)))=A from hM,
      dot_add_right,dot_smul_right,oriented_as_amplitude hpos]
    unfold transverse P amplitude
    rw [dot_sub_right]
    ring
  have hCost := (lt_div_iff₀ h.he).mp hlim
  have hCost' := mul_le_mul_of_nonneg_right hCost.le (h.Ppos n).le
  change d*(lo*P Y j n) ≤ dot l (u (Y (J j n+1))-U) at hBound
  rw [hEq] at hBound
  change trigger * P Y j n ≤ transverse Y U l j n
  unfold trigger at hCost' ⊢
  nlinarith only [hBound,hCost']

/-- Real, nonneutral one-tie same-sign tails cannot keep mixing 00/01.
The proof uses one tilted linear potential, not a run-length bound. -/
theorem Aligned.phase_of_negative (h : Aligned η Y U t A B j)
    (hNeg : SingleTail.exponent η U A < 0) (hclean : ∀ n, g (u (Y n)) t ≠ 0)
    (hN : commonTangent A t≠0) : PhaseMasks Y := by
  let l := transverseAxis A t
  obtain ⟨cap,loss,hCap,hLoss,hLim,hDec⟩ := h.decay hNeg
  obtain ⟨gain,hGain,hDrift,hLittle⟩ := h.transverse_bound l h.axis_A (h.axis_B hN)
  obtain ⟨trigger,hT,hTrig⟩ := h.real_anchor hclean
  let mix (n : ℕ) := mid Y j n = B
  let C := smoothC η Y t A j
  let Z := transverse Y U l j
  have hh := tilted_no_mix (P:=P Y j) (Z:=Z) (C:=C) (mix:=mix)
    h.Ppos hGain hLoss hCap hT (h.transverse_limit l) hLim
    (hDec.mono fun _ h => h.2.1)
    (by
      filter_upwards [hDrift,hDec] with n h₀ h₁ hn
      exact ⟨h₀ hn,by
        change smoothC η Y t A j (n+1)-smoothC η Y t A j n ≤ cap*P Y j n
        linarith only [h₁.2.2.1,h₁.1, (h.Ppos n).le]⟩)
    (by
      intro ε hε
      filter_upwards [hLittle ε hε,h.which,hDec] with n h₀ h₁ h₂ hn
      have ha := h₁.resolve_right hn
      exact ⟨h₀ ha,h₂.2.2.2 ha⟩)
    (by
      filter_upwards [hTrig,h.which] with n h₀ h₁ hn hm
      exact h₀ (h₁.resolve_right hn) hm)
  have hMid : ∃ V : Finset Site, ∀ᶠ n in atTop, mid Y j n = V := by
    rcases hh with h0|h0
    · exact ⟨B,h0⟩
    · exact ⟨A,(h.which.and h0).mono fun _ ⟨a,b⟩ => a.resolve_right b⟩
  obtain ⟨V,hV⟩ := hMid
  obtain ⟨N,hF⟩ := eventually_atTop.mp (h.low.and hV)
  apply phaseMasks_of_period
  refine eventually_atTop.mpr ⟨j+2*N,fun n hn => ?_⟩
  let m := (n-j)/2
  have hm : N ≤ m := by unfold m;omega
  have he : n=J j m ∨ n=J j m+1 := by unfold J m;omega
  rcases he with he|he
  · rw [he,←J_next]; exact (hF (m+1) (by omega)).1.trans (hF m hm).1.symm
  · rw [he,show J j m+1+2=J j (m+1)+1 by rw [J_next]]
    exact (hF (m+1) (by omega)).2.trans (hF m hm).2.symm

#print axioms Aligned.real_anchor
#print axioms Aligned.phase_of_negative
end MAIS.CoinLine.Parity.Sparse

