import ChamberFiveZeros
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology Polynomial
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
theorem actual_mark_normal (x : Raw45) (t : ℝ) (h : (rawData x).P.h ≠ 0)
    (hp : 0 < (rawData x).curve.atRow t 0) (ha : (rawData x).curve.atRow t 1 ≠ 0)
    (hmark : some t ∈ (rawData x).positions) :
    pairNormal (x,t,actualRatio (x,t)) = 0 := by
  let c := (rawData x).curve
  let r := c.atRow t
  have hd : c.axes.2.2 ≠ 0 := h
  rw [(rawData x).position_eq h] at hmark
  obtain ⟨z,hz⟩ := hmark
  have hz' : r = Q c.axes z := hz
  have hc : C₆ c.axes r = 0 := by rw [hz']; exact (square_tests hd z).2.2
  have hn : r 0 * r 1 ≠ 0 := mul_ne_zero (ne_of_gt hp) ha
  change c.axes.2.1 * r 3 - c.axes.1 * r 4 -
    (left c.axes r / (r 0 * r 1)) * (c.axes.2.1 * r 1 - c.axes.1 * r 2) = 0
  apply (mul_right_cancel₀ hn)
  rw [zero_mul,sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hn]
  simp only [C₆,left,right] at hc ⊢
  linear_combination -c.axes.1*hc

theorem seven_root_universe (x : Raw45) (h : (rawData x).P.h ≠ 0)
    (f : Fin 7 → ℝ) (hinj : Function.Injective f)
    (hz : ∀ i, rootResidual (x,f i) = 0)
    (hn : (rawData x).curve.rA ≠ 0) :
    (∀ t, rootResidual (x,t)=0 → ∃ i, f i = t) ∧ ¬ (rawData x).curve.infinite := by
  let c := (rawData x).curve
  have hv := (rawData x).valid h
  have he (t : ℝ) : c.rA.IsRoot t ↔ rootResidual (x,t) = 0 := by
    change c.rA.eval t = 0 ↔ Ra c.axes (c.atRow t) = 0
    rw [(c.tests t).1]
  let S := c.rA.roots.toFinset
  have sub : Set.range f ⊆ (S : Set ℝ) := by
    rintro _ ⟨i,rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((he _).mpr (hz i)))
  have hcard := Set.ncard_le_ncard sub S.finite_toSet
  rw [Set.ncard_range_of_injective hinj,Nat.card_fin,Set.ncard_coe_finset] at hcard
  have upper : S.card ≤ 7 := (c.rA.roots.toFinset_card_le.trans (card_roots' c.rA)).trans (Curve.degrees hv).1
  have eq : (S : Set ℝ) = Set.range f := by
    symm
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_coe_finset,Set.ncard_range_of_injective hinj,Nat.card_fin]
    exact upper
  constructor
  · intro t ht
    have ht' : t ∈ (S : Set ℝ) := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((he _).mpr ht))
    rw [eq] at ht'
    exact ht'
  · intro hi
    have hsmall : S.card ≤ 6 := (c.rA.roots.toFinset_card_le.trans (card_roots' c.rA)).trans (Curve.smaller hv hi).1
    omega

#print axioms actual_mark_normal
#print axioms seven_root_universe
end
end Chapter10.WeakJacobian.Paper.Pert

namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Polynomial
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
theorem complete_mark_list (f : Fin 7 → ℝ) (hf : StrictMono f)
    (hr : ∀ i, Example.R true (f i)=0)
    (u : Fin 7 → Raw45 → ℝ)
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) :
    ∀ᶠ x in 𝓝 baseR, ∀ t : Option ℝ,
      t ∈ (rawData x).positions ↔ ∃ i, t = some (u i x) ∧ movingNormal (u i) x = 0 := by
  have hroot : ∀ᶠ x in 𝓝 baseR, ∀ i, rootResidual (x,u i x) = 0 :=
    eventually_all.mpr fun i => (hb i).solves
  have hpair (i j : Fin 7) : ∀ᶠ x in 𝓝 baseR, i ≠ j → u i x ≠ u j x := by
    by_cases h : i=j
    · simp [h]
    · have hn : u i baseR-u j baseR ≠ 0 := by
        rw [(hb i).start,(hb j).start]
        exact sub_ne_zero.mpr (fun eq => h (hf.injective eq))
      have he := ((hb i).cont.sub (hb j).cont).eventually (isOpen_ne.mem_nhds hn)
      filter_upwards [he] with x hx _
      exact sub_ne_zero.mp hx
  have hinj : ∀ᶠ x in 𝓝 baseR, Function.Injective (fun i => u i x) := by
    have h := eventually_all.mpr (fun i => eventually_all.mpr (fun j => hpair i j))
    filter_upwards [h] with x hx i j eq
    by_contra! hne
    exact hx i j hne eq
  have hH : Continuous (fun x : Raw45 => (rawData x).P.h) := by
    simp only [rawData,rawPrefix,Prefix.h,Prefix.u,Prefix.v]; fun_prop
  have hh0 : (rawData baseR).P.h ≠ 0 := by rw [actual_base]; exact Example.h true
  have hHnear := hH.continuousAt.eventually (isOpen_ne.mem_nhds hh0)
  have hr0 : rootResidual (baseR,0) ≠ 0 := by
    rw [rootResidual_base]
    norm_num [Example.R,Example.Δ,Example.C₀,Example.E₀,Example.change,Example.p,Example.A]
  have hcont : ContinuousAt (fun x : Raw45 => rootResidual (x,0)) baseR :=
    ContinuousAt.comp (g:=rootResidual) (f:=fun x : Raw45 => (x,(0:ℝ))) (rootAnalytic 0).continuousAt (continuousAt_id.prodMk continuousAt_const)
  have htest := hcont.eventually (isOpen_ne.mem_nhds hr0)
  have hp0 (i : Fin 7) : 0 < (rawData baseR).curve.atRow (u i baseR) 0 := by
    rw [(hb i).start,actual_base,Example.row_eq]
    exact Example.pos _
  have ha0 (i : Fin 7) : (rawData baseR).curve.atRow (u i baseR) 1 ≠ 0 := by
    rw [(hb i).start,actual_base,Example.row_eq]
    exact mul_ne_zero (by norm_num : (2:ℝ)≠0) (Example.guard true _ (hr i))
  have hp := eventually_all.mpr fun i => (moving_row_cont (u i) (hb i).cont 0).eventually (Ioi_mem_nhds (hp0 i))
  have ha := eventually_all.mpr fun i => (moving_row_cont (u i) (hb i).cont 1).eventually (isOpen_ne.mem_nhds (ha0 i))
  have hm := eventually_all.mpr fun i => moving_mark_eventually (f i) (hr i) (u i) (hb i)
  filter_upwards [hroot,hinj,hHnear,htest,hp,ha,hm] with x hR hI hH' ht hp' ha' hm'
  have hne : (rawData x).curve.rA ≠ 0 := by
    intro hzero
    apply ht
    change Ra (rawData x).curve.axes ((rawData x).curve.atRow 0) = 0
    rw [← ((rawData x).curve.tests 0).1,hzero,eval_zero]
  obtain ⟨hcomplete,hinfty⟩ := seven_root_universe x hH' (fun i => u i x) hI hR hne
  intro t
  constructor
  · intro hmark
    cases t with
    | none =>
      rw [(rawData x).position_eq hH'] at hmark
      exact (hinfty hmark).elim
    | some t =>
      have hmarked : (rawData x).curve.marked t := by
        have h := hmark
        rw [(rawData x).position_eq hH'] at h
        exact h
      have hz := (Curve.test_roots ((rawData x).valid hH') hmarked).1
      have hr' : rootResidual (x,t)=0 := by
        change Ra (rawData x).curve.axes ((rawData x).curve.atRow t)=0
        rw [← ((rawData x).curve.tests t).1]
        exact hz
      obtain ⟨i,hi⟩ := hcomplete t hr'
      have hm : some (u i x) ∈ (rawData x).positions := by rw [hi]; exact hmark
      exact ⟨i,(congrArg some hi).symm,actual_mark_normal _ _ hH' (hp' i) (ha' i) hm⟩
  · rintro ⟨i,rfl,hi⟩
    exact hm' i hi
#print axioms complete_mark_list
end
end Chapter10.WeakJacobian.Paper.Pert
