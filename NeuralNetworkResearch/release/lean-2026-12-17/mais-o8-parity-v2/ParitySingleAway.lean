import ParitySingleRatios

/-! Strict opposing projections cannot support a convergent tail when
the alternating amplitudes have a fixed contraction gap. This rules
out the uniformly nonneutral region without words or spectrum. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Filter Real Mixed MeasureTheory
open scoped Topology
attribute [local irreducible] live

def signedRead (t : Site) (S : State) := label t * a S

theorem abs_signedRead (t : Site) (S : State) :
    |signedRead t S| = |a S| := by rw [signedRead,abs_mul,abs_label,one_mul]

theorem signedRead_ne (t : Site) {S : State} (ha0 : a S ≠ 0) :
    signedRead t S ≠ 0 := by
  intro h
  have hh := abs_signedRead t S
  rw [h,abs_zero] at hh
  exact ha0 (abs_eq_zero.mp hh.symm)

theorem oriented_alternates {Y : ℕ → State} (ha0 : ∀ n, a (Y n) ≠ 0)
    (hAlt : Alternates Y) (t : Site) :
    ∀ᶠ n in atTop, (0 < signedRead t (Y (n+1)) ↔ ¬0 < signedRead t (Y n)) := by
  filter_upwards [hAlt] with n hn
  unfold signedRead
  have h1 : label t = 1 ∨ label t = -1 := by unfold label;split <;> simp
  rcases h1 with ht|ht
  · simpa [ht] using hn
  · simp only [ht,neg_one_mul,neg_pos]
    have hx : a (Y n) < 0 ↔ ¬0 < a (Y n) :=
      ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) (ha0 n)⟩
    have hy : a (Y (n+1)) < 0 ↔ ¬0 < a (Y (n+1)) :=
      ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) (ha0 (n+1))⟩
    rw [hx,hy,hn]

theorem correction_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (M : Finset Site) (t : Site) :
    Tendsto (fun n => correction M t (Y n)) atTop
      (𝓝 (∑ i ∈ M, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t))) := by
  unfold correction
  apply tendsto_finset_sum
  intro i _
  have hm := (g_limit hu i).max (tendsto_const_nhds (x:=(0:ℝ)))
  have ht := (ha.mul hm).const_mul (label i)
  rw [zero_mul,mul_zero] at ht
  exact ((hm.const_mul _).mul (bend_zero.comp ht)).mul_const _

theorem oriented_gate_step (η : ℝ) (S : State) (t : Site) :
    let M := live L (u S)
    g (u (update L eps η S)) t =
      g (u S) t + η * signedRead t S * (label t * normal M t) -
        η * (a S)^2 * correction M t S := by
  rw [gate_step]
  dsimp only
  unfold signedRead
  have hh : label t^2 = 1 := by rw [←sq_abs,abs_label,one_pow]
  linear_combination -η * a S * normal (live L (u S)) t * hh

theorem opposite_contract_impossible {Y : ℕ → State} {η : ℝ} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0)
    (ho : label t * normal (live L U) t < 0)
    (hi : 0 < label t * normal (insert t (live L U)) t)
    {θ : ℝ} (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hcontract : ∀ᶠ n in atTop, rate Y n ≤ θ) : False := by
  classical
  let F := live L U
  let G := insert t F
  let v (n : ℕ) := g (u (Y n)) t
  let c₁ := label t * normal G t
  have hc₁ : 0 < c₁ := hi
  let B : ℝ := (∑ i ∈ G, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t)) + 1
  have hb : 0 < B := by
    apply add_pos_of_nonneg_of_pos _ one_pos
    apply sum_nonneg
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    have hx : 0 ≤ ip (x i) (x t) := by unfold ip x;positivity
    positivity
  have hB : ∀ᶠ n in atTop, correction G t (Y n) < B := by
    exact (correction_limit ha hu G t).eventually
      (gt_mem_nhds (show (∑ i ∈ G, weight eps i * max (g U i) 0 * (1/4) * ip (x i) (x t)) < B
        by unfold B;linarith))
  have hB' : ∀ᶠ n in atTop, correction G t (Y (n+1)) < B :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hB
  have hsmall : ∀ᶠ n in atTop, |a (Y n)| < c₁*(1-θ)/(4*B) :=
    ha.abs.eventually (gt_mem_nhds (by
      rw [abs_zero]
      exact div_pos (mul_pos hc₁ (sub_pos.mpr hθ)) (by positivity)))
  have heq := eventual_mask_eq hu ht huniq
  have heq' := opposite_pair_mask he hy ha hu ht huniq ho hi
  have hsign := oriented_alternates ha0 hAlt t
  have hsign' := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hsign
  have H : ∀ᶠ n in atTop, (0 < signedRead t (Y n) ↔ ¬0 < signedRead t (Y (n+1))) ∧
      (0 < signedRead t (Y n) → 0 < signedRead t (Y (n+2)) ∧
        ((0 < v n → v n < v (n+2)) ∧ (v n < 0 → v (n+2) < v n))) := by
    filter_upwards [hB,hB',hsmall,heq,heq',hsign,hsign',hcontract] with n hb1 hb2 hs hm hm' hns hms hcn
    have hms' : 0 < signedRead t (Y (n+2)) ↔ ¬0 < signedRead t (Y (n+1)) := hms
    refine ⟨by tauto,fun hpos => ⟨by tauto,?_⟩⟩
    let P := |a (Y n)|
    let N := |a (Y (n+1))|
    have hP : 0 < P := abs_pos.mpr (ha0 n)
    have hN : 0 < N := abs_pos.mpr (ha0 (n+1))
    have hneg : signedRead t (Y (n+1)) < 0 :=
      lt_of_le_of_ne (le_of_not_gt (by tauto)) (signedRead_ne t (ha0 (n+1)))
    have hpos' : signedRead t (Y n) = P := by
      unfold P
      rw [←abs_signedRead t (Y n),abs_of_pos hpos]
    have hneg' : signedRead t (Y (n+1)) = -N := by
      unfold N
      rw [←abs_signedRead t (Y (n+1)),abs_of_neg hneg,neg_neg]
    have hNP : N ≤ θ*P := (div_le_iff₀ hP).mp hcn
    have hNP' : N ≤ P := by linarith only [hNP,mul_lt_mul_of_pos_right hθ hP]
    have hD : (1-θ)*P ≤ P-N := by linarith only [hNP]
    have hpairs (M : Finset Site) (hM : live L (u (Y n)) = M) :
        v (n+2)-v n = η * (label t * normal M t) * (P-N) -
        η * (P^2 * correction M t (Y n) + N^2 * correction M t (Y (n+1))) := by
      have h0 := oriented_gate_step η (Y n) t
      have h1 := oriented_gate_step η (Y (n+1)) t
      dsimp only at h0 h1
      rw [←hy n,hM,hpos',←sq_abs (a (Y n))] at h0
      rw [←hy (n+1),hm' hpos,hM,hneg',←sq_abs (a (Y (n+1)))] at h1
      dsimp only [v,P,N]
      linear_combination h0+h1
    constructor
    · intro hp
      have hz : live L (u (Y n)) = G := hm.trans (if_pos hp)
      have hh : 4*B*P < c₁*(1-θ) := by
        have hh1 := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp hs
        nlinarith only [hh1]
      have hsN : N^2 ≤ P^2 := pow_le_pow_left₀ hN.le hNP' 2
      have hpc : P^2 * correction G t (Y n) + N^2 * correction G t (Y (n+1)) ≤ 2*B*P^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hb1.le (sq_nonneg P),
          mul_le_mul_of_nonneg_left hb2.le (sq_nonneg N),
          mul_le_mul_of_nonneg_left hsN hb.le]
      have hcp := mul_le_mul_of_nonneg_left hD hc₁.le
      have hBp : 0 ≤ 2*B*P^2 := by positivity
      have hr : 0 < c₁*(P-N) -
          (P^2 * correction G t (Y n) + N^2 * correction G t (Y (n+1))) := by
        nlinarith only [mul_lt_mul_of_pos_right hh hP,hcp,hpc,hBp]
      have he' := mul_pos he hr
      have hpair := hpairs G hz
      change v (n+2)-v n = η*c₁*(P-N)-_ at hpair
      linarith only [he',hpair]
    · intro hp
      have hz : live L (u (Y n)) = F := hm.trans (if_neg hp.not_gt)
      have hh : 0 < P-N := lt_of_lt_of_le (mul_pos (by linarith) hP) hD
      have ho' : label t * normal F t < 0 := ho
      have hj := mul_neg_of_pos_of_neg he (mul_neg_of_neg_of_pos ho' hh)
      have hc0 := mul_nonneg he.le (add_nonneg
        (mul_nonneg (sq_nonneg P) (correction_nonneg F t (Y n)))
        (mul_nonneg (sq_nonneg N) (correction_nonneg F t (Y (n+1)))))
      linarith only [hpairs F hz,hj,hc0]
  obtain ⟨n,hn⟩ := eventually_atTop.mp H
  have hn' : ∃ j ≥ n, 0 < signedRead t (Y j) := by
    by_cases h : 0 < signedRead t (Y n)
    · exact ⟨n,le_rfl,h⟩
    · exact ⟨n+1,by omega,by
        by_contra hn1
        exact h ((hn n le_rfl).1.mpr hn1)⟩ 
  obtain ⟨j,hj,hpos⟩ := hn'
  have hlim : Tendsto (fun k : ℕ => |v (j+2*k)|) atTop (𝓝 0) := by
    have ht' : Tendsto (fun k : ℕ => j+2*k) atTop atTop := by
      simpa only [add_comm j] using parity_time j
    simpa only [ht,abs_zero,Function.comp_apply] using ((g_limit hu t).comp ht').abs
  have grow (k : ℕ) : 0 < signedRead t (Y (j+2*k)) ∧ |v j| ≤ |v (j+2*k)| := by
    induction k with
    | zero => simp [hpos]
    | succ k ih =>
      obtain ⟨h1,h2,h3⟩ := (hn (j+2*k) (by omega)).2 ih.1
      rw [show j+2*(k+1)=j+2*k+2 by omega]
      refine ⟨h1,ih.2.trans ?_⟩
      rcases lt_or_gt_of_ne (hclean (j+2*k)) with hh|hh
      · rw [abs_of_neg hh,abs_of_neg ((h3 hh).trans hh)]
        exact neg_le_neg (h3 hh).le
      · rw [abs_of_pos hh,abs_of_pos (hh.trans (h2 hh))]
        exact (h2 hh).le
  have h0 : 0 < |v j| := abs_pos.mpr (hclean j)
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds h0)).exists
  exact hk.not_ge (grow k).2

#print axioms opposite_contract_impossible

attribute [local instance] netHaar in
theorem ae_opposite_confined {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      label t * normal (live L U) t < 0 →
      0 < label t * normal (insert t (live L U)) t →
      (2-limitQ η U)^2 ≤ 8*η := by
  filter_upwards [clean_training_readouts η] with S hclean U hv t ht huniq ho hi
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hAlt := hv.2.1
  have hplain := hv.2.2.2.2.2.1
  have hqu : limitQ η U < 2 := by linarith only [hv.2.2.2.2.2.2.1]
  have hsmall : η/2 < 1/((256:ℝ)*L^2) := by
    have hconstant : ηA/2 < 1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [he',hconstant]
  have hql := hsmall.trans hplain
  by_contra! hbad
  have hcut : η/2 < (2-limitQ η U)^2/16 := by linarith
  have contract := physical_ratio_contract he he' hy ha0 ha hu hAlt hql hqu hcut
  exact opposite_contract_impossible he hy ha0 ha hu hAlt ht huniq
    (fun n => hclean n t) ho hi (by linarith)
    (by linarith [hql]) (contract.mono fun n hn => hn.le)

#print axioms ae_opposite_confined
end MAIS.CoinLine.Parity.SingleTail
