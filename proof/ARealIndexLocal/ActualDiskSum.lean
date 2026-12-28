module

public import ARealIndexLocal.ActualChartIndex

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Filter Topology Set unitInterval Finset
open MultiplicationBudget.AEndWinding MultiplicationBudget.ARealIndex.Sphere
open scoped BigOperators
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable (d : Input ℝ)

/-- Arbitrarily large true sphere radii provide arbitrarily large disk
    and standardized X bounds at the ends. -/
theorem choose_large_R (η R₀ M : ℝ) (hR₀ : 0<R₀) :
    ∃ R>R₀, 0<R ∧ |η|<R^2 ∧ M<Real.sqrt ((R^2+η)/2) ∧ M<Real.sqrt ((R^2-η)/2) := by
  let L := 1+|M|+|η|
  let R := max R₀ (2*L)+1
  have hL : 0<L := by unfold L; positivity
  have hR : R₀<R := by unfold R; linarith [le_max_left R₀ (2*L)]
  have hpos : 0<R := hR₀.trans hR
  have hlarge : 2*L<R := by unfold R; linarith [le_max_right R₀ (2*L)]
  have hRsq : (2*L)^2<R^2 := by
    nlinarith [mul_pos (sub_pos.mpr hlarge) (by positivity : 0<R+2*L)]
  have hm : |M|≤L := by unfold L; linarith [abs_nonneg η]
  have hηL : |η|≤L := by unfold L; linarith [abs_nonneg M]
  have hL1 : 1≤L := by unfold L; linarith [abs_nonneg M,abs_nonneg η]
  have hMsq : |M|^2≤L^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by positivity : 0≤L+|M|)]
  have hηsq : |η|≤L^2 := by
    have H := mul_nonneg (sub_nonneg.mpr hL1) hL.le
    nlinarith
  have hη : |η|<R^2 := by nlinarith [sq_pos_of_pos hL]
  have hMplus : |M|^2<(R^2+η)/2 := by nlinarith [sq_pos_of_pos hL,neg_abs_le η]
  have hMminus : |M|^2<(R^2-η)/2 := by nlinarith [sq_pos_of_pos hL,le_abs_self η]
  refine ⟨R,hR,hpos,hη,?_,?_⟩
  · exact (le_abs_self M).trans_lt ((Real.lt_sqrt (abs_nonneg M)).mpr hMplus)
  · exact (le_abs_self M).trans_lt ((Real.lt_sqrt (abs_nonneg M)).mpr hMminus)

theorem actual_disk_plane_sum (hop : specialize d actualFullOpen≠0)
    (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) :
    ∃ hfin : {p : ℝ × ℝ | planeField (diskPotential d sg) p=0}.Finite,
      ∑ p∈hfin.toFinset, hessianSign d (diskB d sg p) = -1 := by
  let F := diskPotential d sg
  have hfin : {p : ℝ × ℝ | planeField F p=0}.Finite := disk_zeros_finite d hop hη sg hsg
  have hG := (actual_principal_conditions d _ hop).1
  obtain ⟨θ₀,R₀,hR₀,H⟩ := disk_absolute_winding d hG hη sg hsg
  have hbounded : BddAbove (rad2 '' {p : ℝ × ℝ | planeField F p=0}) := (hfin.image rad2).bddAbove
  obtain ⟨M,hM⟩ := hbounded
  obtain ⟨R,hR,hRpos,hb,hplus,_⟩ := choose_large_R (eta d) R₀ M hR₀
  obtain ⟨_,_,hc,hn,he,hw⟩ := H R hR
  have hbound (p : ℝ × ℝ) (hp : planeField F p=0) : rad2 p<endρ d R :=
    (hM ⟨p,hp,rfl⟩).trans_lt hplus
  have hsum := disk_index_sum F (endρ d R) θ₀ (endρ_pos d R hb) hfin hbound
    (diskPotential_smooth d sg hη) (fun p => hessianSign d (diskB d sg p))
    (fun q hq hz => actual_disk_polar_local d hop hη sg hsg q hq hz)
    (actual_disk_center_local d hop hη sg hsg) hc hn he
  exact ⟨hfin,hsum.trans hw⟩

def diskStationarySet (sg : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | d.stationary p.1 p.2.1 p.2.2 ∧ 0≤sg*(std d p).1}

theorem actual_disk_stationary_sum (hop : specialize d actualFullOpen≠0)
    (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) :
    ∃ hfin : (diskStationarySet d sg).Finite,
      ∑ p∈hfin.toFinset, hessianSign d p = -1 := by
  have hG := (actual_principal_conditions d _ hop).1
  obtain ⟨hf,hsum⟩ := actual_disk_plane_sum d hop hη sg hsg
  have := finite_real_stationary d hop
  have hfinite : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite := Set.toFinite _
  have hfin : (diskStationarySet d sg).Finite := hfinite.subset (fun p hp => hp.1)
  have himage : hf.toFinset.image (diskB d sg)=hfin.toFinset := by
    ext p
    rw [Finset.mem_image,hfin.mem_toFinset]
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hz := hf.mem_toFinset.mp hq
      have hs := (disk_chart_zero d hG.t hG.smooth hη sg hsg q).mp hz
      refine ⟨hs,?_⟩
      unfold diskB
      rw [std_unstd d hG.t]
      change 0≤sg*(sg*Real.sqrt _)
      rw [←mul_assoc,←pow_two,hsg,one_mul]
      exact Real.sqrt_nonneg _
    · rintro ⟨hs,hsgn⟩
      have hright := diskB_diskC d hG.t sg hsg p hs.1 hsgn
      have hz : planeField (diskPotential d sg) (diskC d p)=0 := by
        apply (disk_chart_zero d hG.t hG.smooth hη sg hsg _).mpr
        rw [hright]
        exact hs
      exact ⟨diskC d p,hf.mem_toFinset.mpr hz,hright⟩
  have hi : ∀ p∈hf.toFinset, ∀ q∈hf.toFinset, diskB d sg p=diskB d sg q → p=q := by
    intro p _ q _ he
    exact (diskC_diskB d hG.t sg p).symm.trans ((congrArg (diskC d) he).trans (diskC_diskB d hG.t sg q))
  refine ⟨hfin,?_⟩
  rw [←himage,Finset.sum_image hi]
  exact hsum

end
end MultiplicationBudget.ARealIndexLocal
