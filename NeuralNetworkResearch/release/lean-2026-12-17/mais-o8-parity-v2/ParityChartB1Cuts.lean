import ParityChartB1Step
import ParityHistRelax

/-! The true tied cut and the equality of the different weak first-mask
linear terms at the very same actual starting point. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def axisSite (i : Site) : IVec := (1,(p i:ℤ),(c i:ℤ))
def gSite (i : Site) : ℤ := intDot (axisSite i) gActual
def eSite (i : Site) : ℤ := intDot (axisSite i) eActual
def actualCut (i : Site) : ℝ := -(intG:ℝ)*(eSite i:ℝ)/((intE:ℝ)*(gSite i:ℝ))

theorem actual_cut_coeff_prime {i : Site} (hi : H i=0) :
    (gSite i:PR)≠0 ∧ (eSite i:PR)≠0 := by
  unfold gSite eSite
  rw [←primeDot_cast,←primeDot_cast]
  exact real_axes_tied_prime hi

theorem gSite_ne {i : Site} (hi : H i=0) : (gSite i:ℝ)≠0 := by
  have h : gSite i≠0 := by
    intro h0
    exact (actual_cut_coeff_prime hi).1 (by rw [h0,Int.cast_zero])
  exact_mod_cast h

theorem site_dot_hidden (i : Site) (y : Hidden3) : dot (intToHidden (axisSite i)) y=g y i := by
  simp only [dot,intToHidden,axisSite,Int.cast_one,Int.cast_natCast,g,gate,x]
  ring

theorem actual_cut_iff {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {i : Site} (hi : H i=0) (a : ℝ) (y : Plane) :
    Val.OnCut (actualCut i) (actualCoord b a y) ↔ g (planeH b y) i=0 := by
  let u := hiddenD • planeH b y
  have hu : dot vHidden u=0 := by rw [show u=hiddenD • planeH b y from rfl,dot_smulR,v_perp_planeH hb,mul_zero]
  have hP := congrArg (dot (intToHidden (axisSite i))) (coord_reconstruct hu)
  change dot (intToHidden (axisSite i)) u =
    dot (intToHidden (axisSite i)) ((coordB u/(intG:ℝ)) • gHidden + (coordC u/(intE:ℝ)) • eHidden) at hP
  rw [show u=hiddenD • planeH b y from rfl,dot_smulR,site_dot_hidden,dot_addR,dot_smulR,dot_smulR,
    gHidden,eHidden,dot_intToHidden,dot_intToHidden] at hP
  change hiddenD*g (planeH b y) i =
      (coordB u/(intG:ℝ))*(gSite i:ℝ)+(coordC u/(intE:ℝ))*(eSite i:ℝ) at hP
  have hQ : (coordB u/(intG:ℝ))*(gSite i:ℝ)+(coordC u/(intE:ℝ))*(eSite i:ℝ) =
      ((gSite i:ℝ)/(intG:ℝ))*(coordB u-actualCut i*coordC u) := by
    unfold actualCut
    field_simp [intG_ne,intE_ne,gSite_ne hi]
    ring_nf <;> simp only [mul_inv_cancel₀ intG_ne,one_mul]
  change coordB u=actualCut i*coordC u ↔ g (planeH b y) i=0
  have hNe := div_ne_zero (gSite_ne hi) intG_ne
  rw [←sub_eq_zero]
  rw [hQ] at hP
  constructor
  · intro h
    rw [h,mul_zero] at hP
    exact (mul_eq_zero.mp hP).resolve_left hiddenD_ne
  · intro h
    rw [h,mul_zero] at hP
    exact (mul_eq_zero.mp hP.symm).resolve_left hNe

theorem relaxed_baseSum_eq {b : OrthonormalBasis (Fin 3) ℝ E3} {m n : OpenMasks b}
    {z : History.Row} (hm : relaxed b m z) (hn : relaxed b n z) :
    baseSum (openChoice m) (fun i => g (planeH b z.2.2) i)=
      baseSum (openChoice n) (fun i => g (planeH b z.2.2) i) := by
  let f (i : Site) := weight eps i*label i*g (planeH b z.2.2) i/2
  have h (a : OpenMasks b) : baseSum (openChoice a) (fun i => g (planeH b z.2.2) i)=
      ∑ i : Site, if i∈pattern (openChoice a) then f i else 0 := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  rw [h m,h n]
  apply sum_congr rfl
  intro i _
  have hNot (hh : H i≠0) (a : OpenMasks b) :
      i∈pattern (openChoice a) ↔ 0<H i := by simp only [pattern_iff,hh,false_and,or_false]
  by_cases hp : i∈pattern (openChoice m) <;> by_cases hq : i∈pattern (openChoice n)
  · simp [hp,hq]
  · have h0 : H i=0 := by by_contra h0; exact hq ((hNot h0 n).mpr ((hNot h0 m).mp hp))
    have hg := le_antisymm ((hn i h0).2 hq) ((hm i h0).1 hp)
    simp [hp,hq,f,hg]
  · have h0 : H i=0 := by by_contra h0; exact hp ((hNot h0 m).mpr ((hNot h0 n).mp hq))
    have hg := le_antisymm ((hm i h0).2 hp) ((hn i h0).1 hq)
    simp [hp,hq,f,hg]
  · simp [hp,hq]

theorem first_weak_dot_eq {η : ℝ} (hη : 0<η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {m n : OpenMasks b} (s : ℝ) (x : Plane) (hm : relaxed b m (0,s,x)) (hn : relaxed b n (0,s,x)) :
    let u := hiddenD • planeH b x
    dot (intToHidden (dgForce (openChoice m))) u=
      dot (intToHidden (dgForce (openChoice n))) u := by
  dsimp only
  have h := relaxed_baseSum_eq hm hn
  rw [scaled_pairing_original hη hb,scaled_pairing_original hη hb,
    fixedGradient_original hη hb,fixedGradient_original hη hb,real_inner_smul_left,real_inner_smul_left,
    show planeE b x=hiddenE (planeH b x) by simp [planeH],baseForce_inner,baseForce_inner]
  rw [h]

theorem first_weak_term_eq {η : ℝ} (hη : 0<η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {m n : OpenMasks b} (s : ℝ) (x : Plane) (hm : relaxed b m (0,s,x)) (hn : relaxed b n (0,s,x)) :
    let U := actualCoord b 1 x
    ((intP (openChoice m)-intP (openChoice n):ℤ):ℝ)*U.2.1/(intG:ℝ) +
      ((intQ (openChoice m)-intQ (openChoice n):ℤ):ℝ)*U.2.2/(intE:ℝ)=0 := by
  let u := hiddenD • planeH b x
  have hu : dot vHidden u=0 := by rw [show u=hiddenD • planeH b x from rfl,dot_smulR,v_perp_planeH hb,mul_zero]
  have h := first_weak_dot_eq hη hb s x hm hn
  change dot (intToHidden (dgForce (openChoice m))) u =
    dot (intToHidden (dgForce (openChoice n))) u at h
  rw [dg_dot_coord _ hu,dg_dot_coord _ hu] at h
  change ((intP (openChoice m)-intP (openChoice n):ℤ):ℝ)*coordB u/(intG:ℝ) +
      ((intQ (openChoice m)-intQ (openChoice n):ℤ):ℝ)*coordC u/(intE:ℝ)=0
  simp only [Int.cast_sub]
  linear_combination h

#print axioms actual_cut_iff
#print axioms first_weak_term_eq


end MAIS.CoinLine.ParityChart
