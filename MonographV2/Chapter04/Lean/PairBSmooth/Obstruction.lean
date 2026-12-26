module

public import PairBSmooth.Distance

/-! PAIR-CHARTS. The obstruction varies smoothly at every pair with nonzero top entries. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent
open MeanPair (Smooth)

variable {u : Ordinary} {G D : ℝ[X]}

lemma true_zero (h : u ∈ joint 20 12 Pair) (hu : regular u) :
    ∃ v : Angle, obstruction (u,v.1) = 0 := by
  obtain ⟨G,D,hg,eg,ed,rfl⟩ := h
  simp only [regular,fromVec_vec eg,fromVec_vec ed] at hu
  have h₁ := normal_head (by decide : 0 < 20) eg hu.1
  have h₂ := normal_head (by decide : 0 < 12) ed hu.2
  have h₃ := supportsB G D hg eg ed hu.1 hu.2
  have hm := (passes_iff h₁ h₂).mp (true_passes ⟨_,_,h₁,h₂,h₃,rfl⟩)
  have he := (head_B ..).mp hm.1
  obtain ⟨v,hv,ht⟩ := (circle_iff _).mp hm.2
  refine ⟨⟨v,hv⟩,(obstruction_zero _ _).mpr ?_⟩
  simp only [rawError,dataB,compute,partner,fromVec_vec eg,fromVec_vec ed,corrected,he,
    map_zero,zero_mul,add_zero]
  exact ⟨True.intro,ht⟩

lemma smooth_pair (h : regular u) :
    Smooth u compute ∧ Smooth u partner :=
  ⟨smooth_normal (smooth_read Prod.fst (by fun_prop)) (fun i => fromVec_cap _ _) h.1,
    smooth_normal (smooth_read Prod.snd (by fun_prop)) (fun i => fromVec_cap _ _) h.2⟩

lemma smooth_residue (h : regular u) : ContDiffAt ℝ 1 rawError u := by
  obtain ⟨hg,hd⟩ := smooth_pair h
  exact (contDiffAt_const.mul (smooth_drop5 hd 12) |>.sub (smooth_drop5 hg 20)).add
    ((smooth_quartD hg hd).mul (smooth_quartE hg hd))

lemma smooth_data (h : regular u) : ContDiffAt ℝ 1 dataB u := by
  obtain ⟨hg,hd⟩ := smooth_pair h
  have hc := hg.add ((MeanPair.smooth_fixed (X^15)).cmul (smooth_residue h))
  exact smooth_recover hc hd

set_option maxHeartbeats 800000 in
lemma smooth_hom {z : Data × ℝ × ℝ} :
    ContDiffAt ℝ 1 (fun v : Data × ℝ × ℝ => hom v.1 v.2.1 v.2.2) z := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [hom,tC,tJ,tc,tf,ta,ρ] <;> fun_prop

def remaining (v : Data × ℝ × ℝ) :=
  (v.2.2*v.1.2.1 2+v.2.1*v.1.1 4,v.2.2*v.1.2.1 3+v.2.1*v.1.1 7,
    minor (x v.1) (hom v.1 v.2.1 v.2.2))

set_option maxHeartbeats 600000 in
lemma smooth_remaining (v : Data × ℝ × ℝ) : ContDiffAt ℝ 1 remaining v := by
  have hy := smooth_hom (z:=v)
  have hx : ContDiffAt ℝ 1 (fun q : Data × ℝ × ℝ => x q.1) v := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [x] <;> fun_prop
  unfold remaining
  refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) ?_)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact ((contDiffAt_pi.mp hx i).mul (contDiffAt_pi.mp hy j)).sub
    ((contDiffAt_pi.mp hx j).mul (contDiffAt_pi.mp hy i))

lemma smooth_obstruction {v : Ordinary × ℝ × ℝ} (hv : regular v.1) :
    ContDiffAt ℝ 1 obstruction v := by
  have hx : ContDiffAt ℝ 1 (fun q : Ordinary × ℝ × ℝ => dataB q.1) v :=
    (smooth_data hv).comp v contDiffAt_fst
  exact ((smooth_residue hv).comp v contDiffAt_fst).prodMk
    ((smooth_remaining _).comp v (hx.prodMk contDiffAt_snd))

end
end MultiplicationBudget.PairBSmooth
