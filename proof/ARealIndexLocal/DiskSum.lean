module

public import ARealIndexLocal.DiskCenter

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Finset Filter Topology unitInterval
open scoped BigOperators
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem rad2_eq_zero_of_zero : rad2 (0 : ℝ × ℝ)=0 := by simp [rad2]

/-- Actual disk index identity, obtained by excising a small center hole
    and cancelling the polar cut via the finite rectangular grid. The center
    contributes its local index if it is a zero, and zero otherwise. -/
theorem disk_index_sum (F : (ℝ × ℝ) → ℝ) (b θ₀ : ℝ) (hb : 0<b)
    (hfin : {p : ℝ × ℝ | planeField F p=0}.Finite)
    (hbound : ∀ p, planeField F p=0 → rad2 p<b)
    (hsm : ∀ p, ContDiffAt ℝ 2 F p)
    (K : ℝ × ℝ → ℤ)
    (hloc : ∀ q, 0<q.1 → planeField F (polarMap q)=0 →
      AIndexGeometry.hasLocalIndex (polarPull F) q (K (polarMap q)))
    (hcenter : planeField F 0=0 → ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector (planeField F) 0 r))
        (hn : ∀ t, localMapVector (planeField F) 0 r t≠0),
        loopWinding (pairLoop _ hc hn (localMapVector_closed _ 0 r))=K 0)
    (hc : Continuous (planarLoopVector F b θ₀)) (hn : ∀ t, planarLoopVector F b θ₀ t≠0)
    (he : planarLoopVector F b θ₀ 1=planarLoopVector F b θ₀ 0) :
    ∑ p∈hfin.toFinset, K p = loopWinding (pairLoop _ hc hn he) := by
  let Z := {p : ℝ × ℝ | planeField F p=0}
  obtain ⟨δ,hδ,Hδ⟩ := finite_center_isolation Z hfin
  obtain ⟨θ,Hθ⟩ := seam_angle_exists Z hfin
  let k₀ : ℤ := if planeField F 0=0 then K 0 else 0
  have hinner : ∃ ε>0, ∀ r, 0<r → r<ε →
      ∃ (hcI : Continuous (planarLoopVector F r θ))
        (hnI : ∀ t, planarLoopVector F r θ t≠0)
        (heI : planarLoopVector F r θ 1=planarLoopVector F r θ 0),
      loopWinding (pairLoop _ hcI hnI heI)=k₀ := by
    by_cases hz : planeField F 0=0
    · obtain ⟨ε,hε,Hε⟩ := disk_inner_center F (K 0) hsm (hcenter hz)
      refine ⟨ε,hε,?_⟩
      intro r hr hlt
      simpa [k₀,hz] using Hε r hr hlt θ
    · refine ⟨δ,hδ,?_⟩
      intro r hr hlt
      have hfill (p : ℝ × ℝ) (hp : rad2 p≤r) : planeField F p≠0 := by
        intro he
        have hp0 := Hδ p he (hp.trans_lt hlt)
        exact hz (hp0 ▸ he)
      simpa [k₀,hz] using disk_inner_fill F r θ hr hsm hfill
  obtain ⟨ε,hε,Hε⟩ := hinner
  let a := min δ (min ε b)/2
  have ha : 0<a := half_pos (lt_min hδ (lt_min hε hb))
  have hdlt : a<δ := by unfold a; linarith [min_le_left δ (min ε b)]
  have helt : a<ε := by unfold a; linarith [min_le_right δ (min ε b),min_le_left ε b]
  have hab : a<b := by unfold a; linarith [min_le_right δ (min ε b),min_le_right ε b]
  have hfin' : {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0}.Finite :=
    hfin.subset (fun p hp => hp.2.2)
  have hI (t : ℝ) : planeField F (polar a t)≠0 := by
    intro hz
    have hrad := polar_rad a t ha.le
    have hp := Hδ (polar a t) hz (hrad.symm ▸ hdlt)
    rw [hp,rad2_eq_zero_of_zero] at hrad
    linarith
  have hO (t : ℝ) : planeField F (polar b t)≠0 := by
    intro hz
    have H := hbound _ hz
    rw [polar_rad _ _ hb.le] at H
    exact lt_irrefl _ H
  obtain ⟨hcI,hnI,heI,hwi⟩ := Hε a ha helt
  obtain ⟨hcO,hnO,heO,hwo⟩ := planarLoop_change_cut F b θ₀ θ (fun _ => hsm _) hc hn he
  have hseam (r : ℝ) (hr : 0<r) (_ : a≤r) (_ : r≤b) :
      planeField F (polar r θ)≠0 ∧ planeField F (polar r (θ+2*Real.pi))≠0 := Hθ r hr
  have H := polar_annular_index_sum F a b θ ha hab hfin' (fun p _ _=>hsm p)
    hI hO hseam K (fun q hq _ _ _ hz => hloc q (ha.trans hq) hz)
    hcO hnO heO hcI hnI heI
  rw [hwo,hwi] at H
  have heq : hfin'.toFinset=hfin.toFinset.erase 0 := by
    ext p
    rw [hfin'.mem_toFinset,Finset.mem_erase,hfin.mem_toFinset]
    constructor
    · rintro ⟨hp,hpb,hz⟩
      refine ⟨?_,hz⟩
      intro hzero
      rw [hzero,rad2_eq_zero_of_zero] at hp
      exact ha.not_ge hp
    · rintro ⟨hne,hz⟩
      refine ⟨?_,(hbound _ hz).le,hz⟩
      by_contra! hsmall
      exact hne (Hδ p hz (hsmall.trans hdlt))
  rw [heq] at H
  by_cases hz : planeField F 0=0
  · have hmem : (0:ℝ × ℝ)∈hfin.toFinset := hfin.mem_toFinset.mpr hz
    have Hsum := Finset.sum_erase_add _ K hmem
    have hK : k₀=K 0 := by simp [k₀,hz]
    rw [hK] at H
    linarith
  · have hnmem : (0:ℝ × ℝ)∉hfin.toFinset := fun hh => hz (hfin.mem_toFinset.mp hh)
    have hK : k₀=0 := by simp [k₀,hz]
    rw [Finset.erase_eq_of_notMem hnmem,hK,sub_zero] at H
    exact H

end
end MultiplicationBudget.ARealIndexLocal
