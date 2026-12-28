module

public import ARealIndexLocal.ActualDiskSum

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Filter Topology Set unitInterval Finset
open MultiplicationBudget.AEndWinding MultiplicationBudget.ARealIndex.Sphere
open scoped BigOperators
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable (d : Input ℝ)

theorem actual_ring_stationary_sum (hop : specialize d actualFullOpen≠0)
    (hη : 0<eta d) :
    ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
      ∑ p∈hfin.toFinset, hessianSign d p = -4 := by
  have hG := (actual_principal_conditions d _ hop).1
  have := finite_real_stationary d hop
  let S : Set (ℝ × ℝ × ℝ) := {p | d.stationary p.1 p.2.1 p.2.2}
  have hS : S.Finite := Set.toFinite _
  have hbounded : BddAbove ((fun p : ℝ × ℝ × ℝ => |(std d p).1|) '' S) :=
    (hS.image _).bddAbove
  obtain ⟨M,hM⟩ := hbounded
  obtain ⟨R₀,hR₀,H⟩ := ring_boundary_fixed d hG hη
  obtain ⟨R,hR,hRpos,hb,_,hminus⟩ := choose_large_R (eta d) R₀ M hR₀
  let q := Real.sqrt ((R^2-eta d)/2)
  have hq : 0<q := Real.sqrt_pos.mpr (by linarith [le_abs_self (eta d)])
  let m := 1+q
  let a := m+endX d (-1) R
  let b := m+endX d 1 R
  let F := ringPotential d m
  have ha : 0<a := by change 0<1+q+(-1)*q; linarith
  have hab : a<b := by change 1+q+(-1)*q<1+q+1*q; linarith
  have hfinAll := ring_zeros_finite d hop hη m
  have hfin : {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0}.Finite :=
    hfinAll.subset (fun p hp=>⟨ha.trans_le hp.1,hp.2.2⟩)
  let Z := {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0}
  obtain ⟨θ,hθ⟩ := seam_angle_exists Z hfin
  obtain ⟨_,hcO,hnO,heO,hcI,hnI,heI,hwO,hwI,hwTotal⟩ := H R hR m ha θ
  have hI (t : ℝ) : planeField F (polar a t)≠0 := planarLoop_angle_nonzero F a θ hnI t
  have hO (t : ℝ) : planeField F (polar b t)≠0 := planarLoop_angle_nonzero F b θ hnO t
  have hseam (r : ℝ) (hr : 0<r) (hra : a≤r) (hrb : r≤b) :
      planeField F (polar r θ)≠0 ∧ planeField F (polar r (θ+2*Real.pi))≠0 := by
    obtain ⟨h1,h2⟩ := hθ r hr
    refine ⟨fun hz => h1 ?_,fun hz => h2 ?_⟩
    · exact ⟨by rw [polar_rad _ _ hr.le]; exact hra,by rw [polar_rad _ _ hr.le]; exact hrb,hz⟩
    · exact ⟨by rw [polar_rad _ _ hr.le]; exact hra,by rw [polar_rad _ _ hr.le]; exact hrb,hz⟩
  have hsm (p : ℝ × ℝ) (hp : a≤rad2 p) (_ : rad2 p≤b) : ContDiffAt ℝ 2 F p :=
    ringPotential_smooth d m hη p (ha.trans_le hp)
  have hsum := polar_annular_index_sum F a b θ ha hab hfin hsm hI hO hseam
    (fun p => hessianSign d (ringB d m p))
    (fun q hqa _ _ _ hz => actual_ring_polar_local d hop hη m q (ha.trans hqa) hz)
    hcO hnO heO hcI hnI heI
  have hwI' : loopWinding (pairLoop _ hcI hnI heI)=3 := by
    rw [reverse_winding] at hwI
    linarith
  rw [hwO,hwI'] at hsum
  norm_num at hsum
  have hmap : hfin.toFinset.image (ringB d m)=hS.toFinset := by
    ext p
    rw [Finset.mem_image,hS.mem_toFinset]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have Hx := hfin.mem_toFinset.mp hx
      exact (ring_chart_zero d hG.t hG.smooth hη m x (ha.trans_le Hx.1)).mp Hx.2.2
    · intro hp
      have hX : |(std d p).1|<q := (hM ⟨p,hp,rfl⟩).trans_lt hminus
      have hx : -(q)<(std d p).1 ∧ (std d p).1<q := abs_lt.mp hX
      have hm : 0<m+(std d p).1 := by dsimp [m]; linarith [hx.1]
      have hright := ringB_ringC d hG.t hη m p hp.1 hm
      have hrad : 0<rad2 (std d p).2 := by
        rw [surface_rad _ hη _ (std_surface d hG.t p hp.1)]
        positivity
      have hr : rad2 (ringC d m p)=m+(std d p).1 := ringTo_rad m _ hrad hm
      have hz : planeField F (ringC d m p)=0 := by
        apply (ring_chart_zero d hG.t hG.smooth hη m _ (hr.symm ▸ hm)).mpr
        rw [hright]
        exact hp
      have hpt : ringC d m p∈Z := by
        change a≤rad2 (ringC d m p) ∧ rad2 (ringC d m p)≤b ∧ planeField F (ringC d m p)=0
        rw [hr]
        refine ⟨?_,?_,hz⟩
        · change m+(-1)*q≤m+(std d p).1; linarith [hx.1]
        · change m+(std d p).1≤m+1*q; linarith [hx.2]
      exact ⟨ringC d m p,hfin.mem_toFinset.mpr hpt,hright⟩
  have hi : ∀ p∈hfin.toFinset, ∀ p'∈hfin.toFinset, ringB d m p=ringB d m p' → p=p' := by
    intro p hp p' hp' he
    have H₁ := ringC_ringB d hG.t hη m p (ha.trans_le (hfin.mem_toFinset.mp hp).1)
    have H₂ := ringC_ringB d hG.t hη m p' (ha.trans_le (hfin.mem_toFinset.mp hp').1)
    exact H₁.symm.trans ((congrArg (ringC d m) he).trans H₂)
  refine ⟨hS,?_⟩
  rw [←hmap,Finset.sum_image hi]
  exact hsum

end
end MultiplicationBudget.ARealIndexLocal
