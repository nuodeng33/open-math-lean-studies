import ParityC3CompactArithmetic
import ParityC3CompactBudget

noncomputable section
namespace MAIS.CoinLine.ParityChart.CompactC3
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

private theorem compact_gap {ι : Type} [Fintype ι] {D : Dynamics ι} {P : Guard ι}
    {T : Set ℝ} (hc : IsCompact T) (hw : Windows D P T) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ T, idealArea D P s = 0 ∨ c ≤ idealArea D P s := by
  choose a b g C hs hg hc0 hgap hrad using (fun x : T => hw x x.2)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun i => Ioo (a i) (b i)) (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hs _⟩)
  have hm (I : Finset T) : ∃ c : ℝ, 0<c ∧ ∀ i ∈ I, c ≤ g i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨c,hc',hmin⟩ := ih
      refine ⟨min c (g i),lt_min hc' (hg i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hmin j h)
  obtain ⟨c,hc',hmin⟩ := hm F
  refine ⟨c,hc',fun s h => ?_⟩
  obtain ⟨i,h⟩ := mem_iUnion.mp (hF h)
  obtain ⟨hi,hs⟩ := mem_iUnion.mp h
  exact (hgap i s (Ioo_subset_Icc_self hs)).imp_right (fun hg' => (hmin i hi).trans hg')

/-! Appendix C.1: arbitrary compact positive longitudinal interval, with
curvature strictly between zero and one everywhere. This has no dependency
on the Gaussian comparison's special curvature window. -/
theorem C3_area_compact {lo hi : ℝ} (hlo : 0<lo) (hOrd : lo≤hi)
    (hq : ∀ s∈Icc lo hi, 0<qRay s ∧ qRay s<1) (Xmin : ℝ) :
    ∃ lo' hi' X ρ : ℝ, 0<lo' ∧ lo'<lo ∧ hi<hi' ∧ 0≤X ∧ Xmin≤X ∧ 0≤ρ ∧ ρ<1 ∧
      (∀ s∈Icc lo' hi', 0<qRay s ∧ qRay s<1) ∧
      ∀ᶠ η : ℝ in 𝓝 0, 0 < η → ∀ Rmax>0,
        ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∃ D : Dynamics (OpenMasks b),
          ActualGuardSlab η b D openChoice ∧ Local D ∧ D.R≤Rmax ∧ D.ρ=ρ ∧
          D.span=Icc lo' hi' ∧ D.box=closedBall (0:Plane) X ∧
          ∃ c C : ℝ, 0<c ∧ 0≤C ∧
            (∀ s ∈ Icc lo hi, idealArea D (physicalGuards η b openChoice) s = 0 ∨
              c ≤ idealArea D (physicalGuards η b openChoice) s) ∧
            ∀ᶠ r : ℝ in 𝓝[>] 0, RelOn
              (History.projected (fun z => terminalCoord η b (r,z))
                (forever D (physicalGuards η b openChoice) r))
              (idealArea D (physicalGuards η b openChoice)) (C*r) (Icc lo hi) := by
  obtain ⟨m,hm,hm',hql⟩ := enlarged_terminal_interval hlo hOrd hq
  obtain ⟨b,hb⟩ := exists_axis_basis
  let lo' := lo-m
  let hi' := hi+m
  have hlo' : 0<lo' := sub_pos.mpr hm'
  have hl : lo'<lo := sub_lt_self _ hm
  have hh : hi<hi' := lt_add_of_pos_right _ hm
  obtain ⟨X,ρ,hX,hρ,hρ',hD⟩ := data_of_interval hb (Xmin:=max 1 Xmin) hlo'
    (hl.le.trans (hOrd.trans hh.le)) hql
  have hX₀ : 0≤X := zero_le_one.trans ((le_max_left _ _).trans hX)
  have hqHi := hq hi ⟨hOrd,le_rfl⟩
  let c₀ := ((qRay hi)^2)⁻¹
  have hc₀ : 1<c₀ := by
    apply (one_lt_inv₀ (sq_pos_of_pos hqHi.1)).mpr
    exact pow_lt_one₀ hqHi.1.le hqHi.2 (by decide : 2 ≠ 0)
  obtain ⟨E,hE,hEρ,hEc⟩ := slack_choice hρ' hc₀
  obtain ⟨k,hk,hbig,hWords⟩ := actual_few_words b hb hE
  have hSpace := planar_window b X (T:=Icc lo hi) isCompact_Icc (fun s hs => (hq s hs).1) hE
  refine ⟨lo',hi',X,ρ,hlo',hl,hh,hX₀,(le_max_right _ _).trans hX,hρ,hρ',hql,?_⟩
  filter_upwards [hD,hWords,hSpace] with η hD hWords hS he Rmax hRmax
  obtain ⟨B,hBR⟩ := hD he Rmax hRmax
  have hCompact : IsCompact (slab B.D) := by
    rw [slab,B.hSpan]; exact isCompact_Icc.prod (isCompact_Icc.prod B.D.compact)
  have hlocal : LocalCounts B.D B.cone (physicalGuards η b openChoice) (Icc lo hi) := by
    apply C4 B.good B.cone hCompact (relaxed_closed b) (fun a z _ => relaxed_weak η b a z)
    intro s hs
    have hu : s ∈ Ioo lo' hi' := ⟨hl.trans_le hs.1,hs.2.trans_lt hh⟩
    have hq' := (hq s hs).1
    have hd : c₀ ≤ dilation s := by
      have hle := qRay_mono_pos (hlo.le.trans hs.1) hs.2
      exact inv_anti₀ (sq_pos_of_pos hq') (pow_le_pow_left₀ hq'.le hle 2)
    have hB : s∈B.D.span := by rw [B.hSpan];exact Ioo_subset_Icc_self hu
    exact axis_of_few_words B hE hEρ hu hq' (hEc.trans_le hd) (hS s hs)
      hk hbig (hWords he B s hB)
  have hConvex : Convex ℝ (slab B.D) := by
    rw [slab,B.hSpan,B.hBox]
    exact (convex_Icc ..).prod ((convex_Icc ..).prod (convex_closedBall ..))
  have hw := physical_windows B.good B.hk B.ctrl B.cone hb hX₀ B.hBox hCompact hConvex
    B.guardData.image_eq (openChoice_unique b) hlocal
  obtain ⟨c,hc,hgap⟩ := compact_gap isCompact_Icc hw
  let f := fun (r : ℝ) (n : ℕ) (z : Base) => finiteLong η b n (r,z)
  let l := fun (r : ℝ) (z : Base) => terminalCoord η b (r,z)
  let h := B.guardData.toPhysicalHistory
  have hs₀ : B.D.span⊆Ici lo' := by rw [B.hSpan];exact fun _ hs => hs.1
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, agrees B.D (physicalGuards η b openChoice) r (f r) ∧
      (∀ n, Measurable (f r n)) ∧ Measurable (l r) ∧
      ∀ z ∈ forever B.D (physicalGuards η b openChoice) r,
        Tendsto (fun n => f r n z) atTop (𝓝 (l r z)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨fun n w z hl hk => physicalHistory_agrees h hr n w z hl hk,
      fun n => (finiteLong_m η b n).comp (measurable_const.prodMk measurable_id),
      (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id),
      fun _ hz => physical_forever_tendsto h B.good hr hlo' hs₀ hz⟩
  obtain ⟨K,hK,hrel⟩ := History.C3 isCompact_Icc hw hg
  exact ⟨b,B.D,B.guardData,B.good,hBR,B.hrho,B.hSpan,B.hBox,c,K,hc,hK,hgap,hrel⟩

#print axioms C3_area_compact

end MAIS.CoinLine.ParityChart.CompactC3
end
