import ParitySlim
/-! Countable localization and transfer by the true finite-time AC laws.
    We never require the full-step map to be invertible at the endpoint. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Set Filter MeasureTheory
open scoped Topology
attribute [local instance] netHaar
attribute [local irreducible] live

def Core (η : ℝ) := {X : State | a X = 0 ∧ |limitQ η (u X)-1| ≤ 1/8}

theorem reset (η : ℝ) (S : State) (n j : ℕ) :
    Z η j (Z η n S) = Z η (n+j) S := by
  induction j with
  | zero => rfl
  | succ j ih => rw [zstep,ih,←Nat.add_assoc,zstep]

theorem fixed_tie_null {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (i : Site) :
    volume {S : State | Fast rate (fun n => Z η n S) ∧
      (∃ W ∈ Core η, Tendsto (fun n => Z η n S) atTop (𝓝 W)) ∧
      Tendsto (fun n => g (u (Z η n S)) i) atTop (𝓝 0)} = 0 := by
  have hlocal (W : Core η) : ∃ B ∈ 𝓝 W.val, LocalCone η B ∧ ShortMasks B := by
    obtain ⟨A,hA,ha⟩ := cone_all he he' W.property.1 W.property.2
    have h0 : u W.val ≠ 0 := by
      intro h'
      have hx := W.property.2
      simp [h',limitQ,g,gate] at hx
      norm_num at hx
    have hn : ∀ᶠ X in 𝓝 W.val, Near (u W.val) (u X) :=
      ((show Continuous u by unfold u;fun_prop).tendsto W.val).eventually (near_nhds _)
    refine ⟨A ∩ {X | Near (u W.val) (u X)},inter_mem hA hn,?_,?_⟩
    · exact fun X hx Y hy => ha X hx.1 Y hy.1
    · exact compress h0 _ (fun X hx => hx.2)
  choose B hB hw using hlocal
  obtain ⟨t,hct,hcover⟩ := (HereditarilyLindelof_LindelofSets (Core η)).elim_countable_subcover
    (fun z : Core η => interior (B z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hB ⟨z,hz⟩)⟩)
  have hn : volume (⋃ z ∈ t, ⋃ k : ℕ, ⋃ n : ℕ, (Z η n) ⁻¹' Zone η (B z) i k) = 0 := by
    apply (measure_biUnion_null_iff hct).mpr
    intro z _
    apply measure_iUnion_null_iff.mpr
    intro k
    apply measure_iUnion_null_iff.mpr
    intro n
    have hac : volume.map (Z η n) ≪ volume :=
      mixed_ac L eps η (Measure.AbsolutelyContinuous.refl (volume : Measure State)) n
    have ha : AEMeasurable (Z η n) volume := (evolve_m 1 L eps η n).aemeasurable
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply ha _).trans_eq
      (hac (zone_null he he' (hw z).1 (hw z).2 i k (Nat.cast_nonneg _))))
  refine measure_mono_null ?_ hn
  rintro S ⟨hf,⟨W,hW,ht⟩,hi⟩
  obtain ⟨z,hz,hm⟩ := mem_iUnion₂.mp (hcover hW)
  obtain ⟨k,hk⟩ := exists_nat_gt ‖W‖
  have hb : ∀ᶠ n in atTop, Z η n S ∈ B z := ht (mem_interior_iff_mem_nhds.mp hm)
  have hc : ∀ᶠ n in atTop, ‖Z η n S‖ ≤ k := ht.norm.eventually (ge_mem_nhds hk)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (hc.and hf))
  refine mem_iUnion₂.mpr ⟨z,hz,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨N,?_⟩⟩⟩
  change Z η N S ∈ Zone η (B z) i k
  refine ⟨fun n => ?_,fun n => ?_,fun n => ?_,?_⟩
  · rw [reset]
    exact (hN _ (Nat.le_add_right N n)).1
  · rw [reset]
    exact (hN _ (Nat.le_add_right N n)).2.1
  · rw [reset,reset,←Nat.add_assoc]
    exact (hN _ (Nat.le_add_right N n)).2.2.le
  · apply (hi.comp (tendsto_add_atTop_nat N)).congr'
    filter_upwards with n
    simp only [Function.comp_apply,reset,Nat.add_comm n N]

theorem no_fast_live {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U : Hidden,
      Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) →
      Tendsto (fun n => u (Z η n S)) atTop (𝓝 U) →
      |limitQ η U-1| ≤ 1/8 → ¬ Fast rate (fun n => Z η n S) := by
  have hs := ae_all_iff.mpr (fun i : Site => measure_eq_zero_iff_ae_notMem.mp
    (fixed_tie_null he he' i))
  filter_upwards [hs,no_frozen_endpoint he] with S h hh
  intro U ha hu hq hf
  have hl : ∃ i : Site, 0 < g U i := by
    by_contra! h'
    have hg : limitQ η U = 0 := by
      unfold limitQ
      rw [Finset.sum_eq_zero,mul_zero]
      intro j _
      simp [max_eq_right (h' j)]
    rw [hg] at hq
    norm_num at hq
  obtain ⟨i,hi⟩ := recurrent_tie hu (hh U ha hu hl)
  apply h i
  let W : State := fun _ => (0,U)
  refine ⟨hf,⟨W,⟨rfl,hq⟩,?_⟩,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact ha.prodMk_nhds hu
  · rw [←hi]
    exact g_limit hu i

end MAIS.CoinLine.Parity
