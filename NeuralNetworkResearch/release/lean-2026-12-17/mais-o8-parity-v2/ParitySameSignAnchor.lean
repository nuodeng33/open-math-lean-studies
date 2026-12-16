import ParitySameSignTail
import ParitySameSignTransverse

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Finset Filter SingleTail
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {A B : Finset Site} {j : ℕ}

/-- If the next middle state enters B after a same-mask pair,
two opposite physical hidden steps of mask A imply a positive
oriented readout drive at the current middle state. -/
theorem Aligned.anchor_readout (h : Aligned η Y U t A B j)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0) :
    ∀ᶠ n in atTop, mid Y j n=A → mid Y j (n+1)=B →
      (2-limitQ η U)/(4*η)*N Y j n ≤ label t*grad0 (Y (J j n+1)) := by
  let ζ : ℝ := if A=live L U then 1 else -1
  have hζ : ζ=1 ∨ ζ= -1 := by unfold ζ; split <;> simp
  have hMasks : A=orientedMask U t ζ false ∧ B=orientedMask U t ζ true ∧
      0<orientedSlope ζ t A := by
    have hn : A≠B := h.ne
    rcases h.side with ⟨hA,hB,hs⟩|⟨hA,hB,hs⟩
    · have hζp : ζ=1 := if_pos hA
      exact ⟨by simpa [orientedMask,hζp] using hA,by simpa [orientedMask,hζp] using hB,
        by simpa [orientedSlope,hζp] using hs⟩
    · have hne : A≠live L U := by rw [←hB]; exact hn
      have hζn : ζ= -1 := if_neg hne
      exact ⟨by simpa [orientedMask,hζn,show (-1:ℝ) ≠ 1 by norm_num] using hA,
        by simpa [orientedMask,hζn,show (-1:ℝ) ≠ 1 by norm_num] using hB,
        by simpa [orientedSlope,hζn] using hs⟩
  let κ := 2-limitQ η U
  have hk : 0<κ := sub_pos.mpr h.hqu
  have hk' : κ<1 := by unfold κ; linarith only [h.hql,h.he]
  have hC := orientedActual_limit h.ha h.hu ζ t A
  let C (n : ℕ) := orientedActual ζ t A (Y n)
  let c := orientedSlope ζ t A
  have hc : 0<c := hMasks.2.2
  have hnxt : Tendsto (fun n : ℕ => J j n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  have ht1 := ((J_tendsto j).comp ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)))
  have ht2 := hnxt.comp ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop))
  have hcomp : ∀ᶠ n in atTop,
      (1-κ/4)*C (J j (n+1)) < C (J j n+1) ∧ 0<C (J j (n+1)) := by
    have hcp : 0<c-(1-κ/4)*c := by nlinarith only [mul_pos hk hc]
    filter_upwards [((hC.comp hnxt).sub ((hC.comp ht1).const_mul (1-κ/4))).eventually
      (lt_mem_nhds hcp),(hC.comp ht1).eventually (lt_mem_nhds hc)] with n h₁ h₂
    exact ⟨sub_pos.mp h₁,h₂⟩
  have hCurv : ∀ᶠ n in atTop, curvature η (Y (J j n+1))-1 < 1-κ/2 := by
    have h' : limitQ η U < 2-κ/2 := by unfold κ at *; linarith only [hk]
    filter_upwards [(curvature_limit η h.ha h.hu).comp hnxt |>.eventually (gt_mem_nhds h')]
      with n hn
    change curvature η (Y (J j n+1)) < 2-κ/2 at hn
    linarith only [hn]
  have hM := orient_mask_tail h.hu h.ht h.huniq hclean hζ
  have hBt : ∀ k, live L (u (Y k)) =
      orientedMask U t ζ (decide (0<orientGate ζ t (Y k))) →
      (live L (u (Y k)) = A → ¬0<orientGate ζ t (Y k)) ∧
      (live L (u (Y k)) = B → 0<orientGate ζ t (Y k)) := by
    intro k he
    by_cases hp : 0<orientGate ζ t (Y k)
    · rw [decide_eq_true hp,←hMasks.2.1] at he
      exact ⟨fun e => (h.ne (e.symm.trans he)).elim,fun _=>hp⟩
    · rw [decide_eq_false hp,←hMasks.1] at he
      exact ⟨fun _=>hp,fun e => (h.ne (he.symm.trans e)).elim⟩
  filter_upwards [h.neg,to_late_shift h.pos 1,to_late_shift h.low 1,
    hnxt.eventually hM,ht2.eventually hM,hcomp,hCurv] with n hn hp hA hm hm' hc' hcur hmid hmid'
  let k := J j n+1
  let k' := J j (n+1)
  have kstep : k'=k+1 := by unfold k k';rw [J_next]
  have r₀ := oriented_actual_step η ζ t (Y k)
  have r₁ := oriented_actual_step η ζ t (Y k')
  rw [←h.hy k,show live L (u (Y k))=A from hmid,←kstep] at r₀
  rw [←h.hy k',show live L (u (Y k'))=A from hA] at r₁
  have hneg : signedRead t (Y k) = -N Y j n := by
    change signedRead t (Y k) = -|a (Y k)|
    rw [←abs_signedRead t (Y k),abs_of_neg hn,neg_neg]
  have hpos : signedRead t (Y k') = P Y j (n+1) := by
    change signedRead t (Y k') = |a (Y k')|
    rw [←abs_signedRead t (Y k'),abs_of_pos hp]
  rw [hneg] at r₀
  rw [hpos] at r₁
  have hnegz := (hBt k hm).1 (show live L (u (Y k))=A from hmid)
  have hposz := (hBt (k'+1) hm').2 (show live L (u (Y (k'+1)))=B from hmid')
  have hSum : 0 < η*(P Y j (n+1)*C k' - N Y j n*C k) := by
    change _ = η*(-N Y j n)*C k at r₀
    change _ = η*P Y j (n+1)*C k' at r₁
    linarith only [r₀,r₁,hposz,le_of_not_gt hnegz]
  have hnn : 0<N Y j n := abs_pos.mpr (h.ha0 _)
  have hprod := mul_lt_mul_of_pos_right hc'.1 hnn
  have hD : (1-κ/4)*N Y j n < P Y j (n+1) := by
    apply (mul_lt_mul_iff_left₀ hc'.2).mp
    have hh := pos_of_mul_pos_right hSum h.he.le
    change _ < _ at hprod
    nlinarith only [hh,hprod]
  have hσ : (-(label t))^2=1 := by rw [neg_sq,label_sq]
  have hSC := scalar_pair_readouts (η:=η) hσ
    (show Y k'=update L eps η (Y k) from by rw [kstep];exact h.hy k)
    (oriented_as_neg_amplitude hn : a (Y k) = -(label t)*|a (Y k)|)
    (by simpa only [neg_neg] using (oriented_as_amplitude hp : a (Y k') = label t*|a (Y k')|))
  change N Y j n-P Y j (n+1) = (2-curvature η (Y k))*N Y j n +
    η*(-label t)*grad0 (Y k) at hSC
  have hCmul := mul_lt_mul_of_pos_right hcur hnn
  have hη := h.he
  apply (mul_le_mul_iff_right₀ hη).mp
  have hE : η*(κ/(4*η)*N Y j n)=κ/4*N Y j n := by field_simp
  change η*(κ/(4*η)*N Y j n) ≤ η*(label t*grad0 (Y k))
  rw [hE]
  change (curvature η (Y k)-1)*N Y j n < (1-κ/2)*N Y j n at hCmul
  nlinarith only [hSC,hD,hCmul]

#print axioms Aligned.anchor_readout
end MAIS.CoinLine.Parity.Sparse

