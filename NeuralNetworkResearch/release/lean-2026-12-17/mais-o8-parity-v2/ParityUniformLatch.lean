import ParitySameSignTail
import ParityAlignedRare
import ParityCrossPot
import ParitySameNearVolume

/-! The small step bound is simultaneous in every pair of masks, gate
and orientation. No bound on real terminal parameters is assumed here. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
attribute [local instance] netHaar
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def Margin (η x y : ℝ) : Prop :=
  0 < x → x < y → ∃ A B e : ℝ, x < A*y ∧ 0<A ∧ B<1 ∧
    8*e ≤ B-A ∧ 0<e ∧ 10*e ≤ 1-B^2 ∧ 1000000*η^2 ≤ e ∧ 4000*η ≤ e

private theorem fixed_margin (x y : ℝ) : ∀ᶠ η : ℝ in 𝓝 0, Margin η x y := by
  by_cases h : 0<x ∧ x<y
  · have hy := h.1.trans h.2
    obtain ⟨A,hA,hA'⟩ := exists_between ((div_lt_one hy).2 h.2)
    obtain ⟨B,hB,hB'⟩ := exists_between hA'
    have hpos := (div_pos h.1 hy).trans hA
    have hBp := hpos.trans hB
    have hb : 0<1-B^2 := by
      linarith only [mul_pos (sub_pos.mpr hB') (add_pos zero_lt_one hBp)]
    let e := min ((B-A)/8) ((1-B^2)/10)
    have he : 0<e := lt_min (div_pos (sub_pos.mpr hB) (by norm_num))
      (div_pos hb (by norm_num))
    have hc : Continuous (fun η : ℝ => 1000000*η^2) := by fun_prop
    have hd : Continuous (fun η : ℝ => 4000*η) := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds (by simpa using he :
      (fun η : ℝ => 1000000*η^2) 0 < e)),
      (hd.tendsto 0).eventually (gt_mem_nhds (by simpa using he :
      (fun η : ℝ => 4000*η) 0 < e))] with η hη hη' _ _
    refine ⟨A,B,e,(div_lt_iff₀ hy).mp hA,hpos,hB',?_,he,?_,hη.le,hη'.le⟩
    · linarith only [show e ≤ (B-A)/8 from min_le_left ..]
    · linarith only [show e ≤ (1-B^2)/10 from min_le_right ..]
  · exact Eventually.of_forall fun η hx hy => (h ⟨hx,hy⟩).elim

private theorem uniform_margin :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ t : Site, ∀ F G : Finset Site, ∀ ζ : ℝ, ζ=1 ∨ ζ= -1 →
      Margin η (orientedSlope ζ t F) (orientedSlope ζ t G) := by
  refine eventually_all.mpr fun t => eventually_all.mpr fun F => eventually_all.mpr fun G => ?_
  filter_upwards [fixed_margin (orientedSlope 1 t F) (orientedSlope 1 t G),
    fixed_margin (orientedSlope (-1) t F) (orientedSlope (-1) t G)] with η h k ζ hζ
  rcases hζ with rfl | rfl
  · exact h
  · exact k

variable {η : ℝ} {S : State} {U : Hidden} {t : Site}

private theorem orient_slopes (ht : g U t=0)
    (hs : (0 < normal (live L U) t ∧ 0 < normal (insert t (live L U)) t) ∨
        (normal (live L U) t < 0 ∧ normal (insert t (live L U)) t < 0)) :
    ∃ ζ : ℝ, (ζ=1 ∨ ζ= -1) ∧ 0 < orientedSlope ζ t (orientedMask U t ζ false) ∧
      orientedSlope ζ t (orientedMask U t ζ false) < orientedSlope ζ t (orientedMask U t ζ true) := by
  have hp : 0 < label t * normal (live L U) t * (label t * normal (insert t (live L U)) t) := by
    rw [mul_mul_mul_comm,←pow_two,label_sq,one_mul]; exact mul_pos_iff.mpr hs
  have hX : 0 < ip (x t) (x t) := by unfold ip x;dsimp;positivity
  have hlt : label t * normal (live L U) t < label t * normal (insert t (live L U)) t := by
    rw [switch_normal (show t ∉ live L U by rw [mem_live,ht];exact lt_irrefl _)]
    exact lt_add_of_pos_right _ (mul_pos (half_pos (weight_pos input.2.2.1 input.2.2.2.1.le t)) hX)
  rcases mul_pos_iff.mp hp with h|h
  · refine ⟨1,.inl rfl,?_⟩
    simpa [orientedSlope,orientedMask] using And.intro h.1 hlt
  · refine ⟨-1,.inr rfl,?_⟩
    simpa [orientedSlope,orientedMask,show (-1:ℝ)≠1 by norm_num] using
      And.intro (neg_pos.mpr h.2) (neg_lt_neg hlt)

private theorem aligned_tangent {A B : Finset Site} {j : ℕ}
    (hv : VisibleEnd η S U) (he : energy (unpack S) ≤ 47/η)
    (h : Aligned η (fun n => Z η n S) U t A B j) : commonTangent A t ≠ 0 := by
  have hp := no_parallel_strict_top h.ht (hv.2.2.2.2.2.2.2.2 he)
  rcases h.side with ⟨ha,_,_⟩|⟨ha,_,_⟩
  · rw [ha]; exact tangent_nonzero _ _ hp
  · rw [ha]; apply tangent_nonzero
    intro s heq
    rw [insert_grad h.off] at heq
    apply hp (s-coeff0 t)
    rw [sub_smul,←heq,add_sub_cancel_right]


/-- A true single limiting tie on a positive-measure candidate must
produce an aligned, negative-exponent nonperiodic tail. -/
theorem aligned_required :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t=0 → (∀ i, i≠t → g U i≠0) →
      ∃ (A B : Finset Site) (j : ℕ),
        Aligned η (fun n => Z η n S) U t A B j ∧ SingleTail.exponent η U A < 0 ∧
        (∀ n, g (u (Z η n S)) t ≠ 0) ∧ commonTangent A t ≠ 0 ∧
        ¬ PhaseMasks (fun n => Z η n S) := by
  filter_upwards [uniform_margin, same_only, gt_mem_nhds nearSpectralStep_pos,
    gt_mem_nhds (show 0<ηA by norm_num [ηA])] with η hM hh hstep hη he
  filter_upwards [hh he, ae_same_requires_near_nonperiodic he hstep.le hη.le,
    aligned_negative η, clean_training_readouts η] with S hs hn hn' hcl U hv hE t ht hu
  have hsig := hs U hv hE t ht hu
  obtain ⟨hnear,hnon⟩ := hn U hv hE t ht hu hsig
  obtain ⟨ζ,hζ,hp,hl⟩ := orient_slopes ht hsig
  let A := orientedMask U t ζ false
  let B := orientedMask U t ζ true
  obtain ⟨α,β,e,hsep,hα,hβ,hAB,he',hsmall,he₂,he₁⟩ := hM t A B ζ hζ hp hl
  have hκ : 2-limitQ η U ≤ e := by
    apply le_trans _ he₁
    by_contra! hn
    linarith only [hnear,mul_pos (sub_pos.mpr hn)
      (show 0 < 2-limitQ η U+4000*η by linarith only [he,hn])]
  have hql : η/2<limitQ η U-1 := by
    have hsmall : ηA/2<1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [hη,hsmall,hv.2.2.2.2.2.1]
  have hqu : limitQ η U<2 := by linarith only [hv.2.2.2.2.2.2.1]
  obtain ⟨hy,ha0,_,ha,hlim⟩ := hv.1
  have hclean := fun n => hcl n t
  obtain ⟨j,hj,hcase⟩ := near_same_start_latch he hy ha0 ha hlim hv.2.1 ht hu hclean
    hζ hp (hp.trans hl) hsep hα hβ hAB he' hsmall he₂ (sub_pos.mpr hqu) hκ
  rcases hcase with h|h
  · exfalso
    apply hnon
    apply phaseMasks_of_period
    filter_upwards [h,to_late_shift h 2] with n h₁ h₂
    exact h₂.trans h₁.symm
  have hAlign : Aligned η (fun n => Z η n S) U t A B j := by
    refine ⟨he,hη.le,hy,ha0,ha,hlim,hv.2.1,hql,hqu,hv.2.2.1,ht,hu,?_,
      Eventually.of_forall hj,h⟩
    dsimp [A,B]
    rcases hζ with rfl|rfl
    · left; simpa [orientedMask,orientedSlope] using hp
    · right
      simpa [orientedMask,orientedSlope,show (-1:ℝ)≠1 by norm_num] using hp
  exact ⟨A,B,j,hAlign,hn' U t A B j hAlign,hclean,aligned_tangent hv hE hAlign,hnon⟩

#print axioms aligned_required
end MAIS.CoinLine.Parity.Sparse
