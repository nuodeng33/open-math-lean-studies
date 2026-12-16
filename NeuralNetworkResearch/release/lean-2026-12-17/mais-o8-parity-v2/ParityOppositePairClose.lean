import ParityOppositePairActual

/-! The actual off-side pair cannot return to the on side in the
strictly double-subcritical opposite-normal regime. This closes the
whole regime via original fixed-mask nullity. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Filter Real MeasureTheory
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem fixed_of_forward_absorption {α : Type*} {M : ℕ → α} {good : ℕ → Prop}
    {F G : α}
    (h : ∀ᶠ n in atTop, (good (n+1) ↔ ¬good n) ∧
      (good n → M (n+1)=M n ∧ (M n=F ∨ M n=G) ∧ (M n=F → M (n+2)=F))) :
    ∃ N : α, ∀ᶠ n in atTop, M n=N := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  by_cases hw : ∃ n≥N, good n ∧ M n=F
  · obtain ⟨n,hn,hp,hf⟩ := hw
    have H (j : ℕ) : good (n+2*j) ∧ M (n+2*j)=F := by
      induction j with
      | zero => simpa using And.intro hp hf
      | succ j ih =>
        rw [show n+2*(j+1)=n+2*j+2 by omega]
        have h0 := hN (n+2*j) (by omega)
        have h1 := hN (n+2*j+1) (by omega)
        refine ⟨?_,(h0.2 ih.1).2.2 ih.2⟩
        have hn0 : ¬ good (n+2*j+1) := fun h => (h0.1.mp h) ih.1
        exact h1.1.mpr hn0
    refine ⟨F,eventually_atTop.mpr ⟨n,fun k hk => ?_⟩⟩
    obtain ⟨j,hj⟩ : ∃ j : ℕ, k=n+2*j ∨ k=n+2*j+1 := ⟨(k-n)/2,by omega⟩
    rcases hj with rfl|rfl
    · exact (H j).2
    · exact ((hN _ (by omega)).2 (H j).1).1.trans (H j).2
  · refine ⟨G,eventually_atTop.mpr ⟨N+1,fun n hn => ?_⟩⟩
    have Gnow (i : ℕ) (hi : N ≤ i) (hg : good i) : M i=G :=
      ((hN i hi).2 hg).2.1.resolve_left (fun hh => hw ⟨i,hi,hg,hh⟩)
    by_cases hgn : good n
    · exact Gnow n (by omega) hgn
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, n=i+1 := ⟨n-1,by omega⟩
      have hg : good i := by have h := (hN i (by omega)).1; tauto
      exact ((hN i (by omega)).2 hg).1.trans (Gnow i (by omega) hg)

theorem actual_opposite_fixed_of_positive_imbalance {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0)
    (ho : label t*normal (live L U) t<0) (hi : 0<label t*normal (insert t (live L U)) t)
    (hpos : ∀ᶠ n in atTop, 0<signedRead t (Y n) → 0<pairImbalance (amplitude Y) n) :
    ∃ M, ∀ᶠ n in atTop, live L (u (Y n))=M := by
  let F := live L U
  let G := insert t F
  let z n := g (u (Y n)) t
  let P := amplitude Y
  let σ := label t
  let good n := 0<signedRead t (Y n)
  have hF : t ∉ F := by change t ∉ live L U; rw [mem_live,ht]; exact lt_irrefl _
  have hshift : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).mpr tendsto_id
  have hAlt' := oriented_alternates ha0 hAlt t
  have hMasks := eventual_mask_eq hu ht huniq
  have hPre := opposite_pair_mask he hy ha hu ht huniq ho hi
  apply fixed_of_forward_absorption (F:=F) (G:=G) (good:=good)
  filter_upwards [hAlt',hMasks,hshift.eventually hMasks,hPre,hpos] with n hs hm hm2 hp hpD
  refine ⟨hs,fun hg => ⟨hp hg,?_,fun hf => ?_⟩⟩
  · change live L (u (Y n)) = F ∨ live L (u (Y n)) = G
    change live L (u (Y n)) = if 0<z n then G else F at hm
    split at hm
    · exact .inr hm
    · exact .inl hm
  have hz : z n≤0 := by
    by_contra! hh
    rw [if_pos hh] at hm
    have himp : F=G := hf.symm.trans hm
    exact hF (himp.symm ▸ mem_insert_self t F)
  have hg1 : signedRead t (Y (n+1))<0 :=
    lt_of_le_of_ne (le_of_not_gt (fun h => (hs.mp h) hg)) (signedRead_ne t (ha0 _))
  have h0 := gate_step η (Y n) t
  have h1 := gate_step η (Y (n+1)) t
  dsimp only at h0 h1
  rw [←hy n,hf,←sq_abs (a (Y n)),
      show η*a (Y n)=η*(σ*P n) from congrArg (fun q : ℝ => η*q) (oriented_as_amplitude hg)] at h0
  rw [←hy (n+1),(hp hg).trans hf,←sq_abs (a (Y (n+1))),
      show η*a (Y (n+1))=η*(-σ*P (n+1)) from
        congrArg (fun q : ℝ => η*q) (oriented_as_neg_amplitude hg1)] at h1
  have hC0 := mul_nonneg (mul_nonneg he.le (sq_nonneg (P n))) (correction_nonneg F t (Y n))
  have hC1 := mul_nonneg (mul_nonneg he.le (sq_nonneg (P (n+1)))) (correction_nonneg F t (Y (n+1)))
  have hD := hpD hg
  change 0<P n-P (n+1) at hD
  have hN : (η*(σ*normal F t))*(P n-P (n+1))<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he ho) hD
  have hzz : z (n+2)≤0 := by
    change z (n+1)=z n + η*(σ*P n)*normal F t-η*(P n)^2*correction F t (Y n) at h0
    change z (n+2)=z (n+1) + η*(-σ*P (n+1))*normal F t-
      η*(P (n+1))^2*correction F t (Y (n+1)) at h1
    nlinarith only [h0,h1,hz,hC0,hC1,hN]
  change live L (u (Y (n+2))) = if 0<z (n+2) then G else F at hm2
  rwa [if_neg hzz.not_gt] at hm2

attribute [local instance] netHaar in
theorem ae_opposite_double_subcritical_impossible {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤47/η →
      ∀ t : Site, g U t=0 → (∀ j, j≠t → g U j≠0) →
      label t*normal (live L U) t<0 → 0<label t*normal (insert t (live L U)) t →
      2*(2-limitQ η U) ≤
        η^2*max (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U)))) := by
  filter_upwards [no_frozen_endpoint he] with S hf U hv hE t ht huniq ho hi
  by_contra! hh
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hql : η/2<limitQ η U-1 := by
    have hsmall : ηA/2<1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [he',hsmall,hv.2.2.2.2.2.1]
  have hqu : limitQ η U<2 := by linarith only [hv.2.2.2.2.2.2.1]
  have hTop := hv.2.2.2.2.2.2.2.2 hE
  have hH := tangent_nonzero (live L U) t (no_parallel_strict_top ht hTop)
  have hp := actual_opposite_positive_imbalance he he' hy ha0 ha hu hv.2.1 hql hqu hv.2.2.1 ht huniq hH ho hi hh
  have hfixed := actual_opposite_fixed_of_positive_imbalance he hy ha0 ha hu hv.2.1 ht huniq ho hi hp
  obtain ⟨i,_,hi'⟩ := hTop
  exact hf U ha hu ⟨i,hi'⟩ hfixed

attribute [local instance] netHaar in
theorem ae_opposite_exact_window {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤47/η →
      ∀ t : Site, g U t=0 → (∀ j, j≠t → g U j≠0) →
      label t*normal (live L U) t<0 → 0<label t*normal (insert t (live L U)) t →
      let K0 := size (gradient0 (live L U))
      let K1 := size (gradient0 (insert t (live L U)))
      η^2*min K0 K1 ≤ 2*(2-limitQ η U) ∧ 2*(2-limitQ η U) ≤ η^2*max K0 K1 := by
  filter_upwards [ae_opposite_double_subcritical_impossible he he'] with S h U hv hE t ht huniq ho hi
  exact ⟨(visible_one_tie_exact_window he he' hv ht huniq).1,h U hv hE t ht huniq ho hi⟩

#print axioms ae_opposite_exact_window
#print axioms actual_opposite_fixed_of_positive_imbalance
#print axioms ae_opposite_double_subcritical_impossible
end MAIS.CoinLine.Parity.SingleTail
