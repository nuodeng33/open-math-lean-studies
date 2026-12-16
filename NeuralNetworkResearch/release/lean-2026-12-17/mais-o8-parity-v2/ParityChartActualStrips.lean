import ParityChartActualBound
import ParityChartStrip
/-! # At a tied original site the actual positive mask guard is an exact nontrivial planar form. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def siteN (i : Site) : E3 := hiddenE (1,(p i:ℝ),(c i:ℝ))

theorem siteN_nonzero (i : Site) : siteN i ≠ 0 := by
  intro h
  have he : hiddenE (1,(p i:ℝ),(c i:ℝ)) = hiddenE (0:Hidden3) := by
    rw [←siteN,h]
    have h0 := hiddenE_smul (0:ℝ) (0:Hidden3)
    simpa only [zero_smul] using h0.symm
  have h1 := congrArg Prod.fst (hiddenE.injective he)
  change (1:ℝ) = 0 at h1
  exact one_ne_zero h1

theorem gate_as_inner (i : Site) (U : Hidden3) : ⟪siteN i,hiddenE U⟫ = g U i := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]
  change ∑ j : Fin 3, (fun j => hiddenE (1,(p i:ℝ),(c i:ℝ)) j) j *
    (fun j => hiddenE U j) j = _
  rw [hiddenE_apply,hiddenE_apply]
  simp [Fin.sum_univ_succ,g,gate,x]
  ring

def guardA (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) := ⟪siteN i,b 1⟫
def guardB (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) := ⟪siteN i,b 2⟫

theorem guard_axis_zero (b : OrthonormalBasis (Fin 3) ℝ E3) (hb : b 0 = unitAxis)
    {i : Site} (hi : H i = 0) :
    ⟪siteN i,b 0⟫ = 0 := by
  have hh : g V i = 0 := by
    have he := ray_height 1 i
    rw [ray,one_smul,hi,Int.cast_zero,mul_zero] at he
    exact he
  rw [hb,unitAxis,real_inner_smul_right,axis,gate_as_inner,hh,mul_zero]

theorem guard_nontrivial (b : OrthonormalBasis (Fin 3) ℝ E3) (hb : b 0 = unitAxis)
    {i : Site} (hi : H i = 0) : guardA b i ≠ 0 ∨ guardB b i ≠ 0 := by
  by_contra! hh
  have he : b.repr (siteN i) = 0 := by
    ext j
    rw [OrthonormalBasis.repr_apply_apply,real_inner_comm]
    fin_cases j
    · exact guard_axis_zero b hb hi
    · exact hh.1
    · exact hh.2
  exact siteN_nonzero i (b.repr.injective (by rw [he,map_zero]))

theorem guard_original_chart {η : ℝ} (hη : 0 < η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    (x : Box) {i : Site} (hi : H i = 0) :
    g (chart η b x).2 i = sideScale η*x.1*(guardA b i*x.2.2.1+guardB b i*x.2.2.2) := by
  rw [←gate_as_inner,chart_hidden hη hb,inner_add_right,gate_as_inner]
  have hh : g (terminal η x.2.1) i = 0 := by
    rw [terminal,ray_height,hi,Int.cast_zero,mul_zero]
  rw [hh,zero_add,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,guardA,guardB]
  ring

theorem guard_sign_in_chart {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) {x : Box} (hx : 0 < x.1) {i : Site} (hi : H i = 0) :
    i ∈ live L (chart η b x).2 ↔ 0 < guardA b i*x.2.2.1+guardB b i*x.2.2.2 := by
  rw [mem_live,guard_original_chart hη hb x hi]
  exact mul_pos_iff_of_pos_left (mul_pos (side_pos hη) hx)

def guardRectangle (a b c e R : ℝ) :=
  {z : Plane | z.1 ∈ Icc (-R) R ∧ z.2 ∈ Icc (-R) R ∧ |a*z.1+b*z.2+c| ≤ e}

theorem guardRectangle_m (a b c e R : ℝ) : MeasurableSet (guardRectangle a b c e R) := by
  exact (measurable_fst measurableSet_Icc).inter
    ((measurable_snd measurableSet_Icc).inter
    (measurableSet_le (by fun_prop : Measurable (fun z : Plane => |a*z.1+b*z.2+c|)) measurable_const))

theorem guardRectangle_le {a b c e R : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) (he : 0 ≤ e) :
    (volume : Measure Plane) (guardRectangle a b c e R) ≤
      ENNReal.ofReal (2*R)*ENNReal.ofReal (2*e/ max |a| |b|) := by
  by_cases h : |b| ≤ |a|
  · rw [max_eq_left h]
    have ha : a ≠ 0 := by
      rcases hne with hn|hn
      · exact hn
      · exact abs_pos.mp ((abs_pos.mpr hn).trans_le h)
    exact bounded_strip_volume ha he (fun z hz => hz.2)
  · have h' := le_of_not_ge h
    rw [max_eq_right h']
    have hb : b ≠ 0 := abs_pos.mp ((abs_nonneg a).trans_lt (lt_of_not_ge h))
    have hmp : MeasurePreserving Prod.swap (volume : Measure Plane) (volume : Measure Plane) :=
      Measure.measurePreserving_swap
    have hm := hmp.measure_preimage (s:=guardRectangle b a c e R) (guardRectangle_m ..).nullMeasurableSet
    have hh : Prod.swap ⁻¹' guardRectangle b a c e R = guardRectangle a b c e R := by
      ext z
      change (z.2 ∈ Icc (-R) R ∧ z.1 ∈ Icc (-R) R ∧ |b*z.2+a*z.1+c| ≤ e) ↔ _
      simp only [guardRectangle,mem_setOf]
      rw [add_comm (b*z.2) (a*z.1)]
      tauto
    rw [hh] at hm
    rw [hm]
    exact bounded_strip_volume hb he (fun z hz => hz.2)

theorem actual_guard_strips {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {i : Site} (hi : H i = 0) (c e R : ℝ) (he : 0 ≤ e) :
    (volume : Measure Plane) (guardRectangle (guardA b i) (guardB b i) c e R) ≤
      ENNReal.ofReal (2*R)*ENNReal.ofReal (2*e/max |guardA b i| |guardB b i|) :=
  guardRectangle_le (guard_nontrivial b hb hi) he

#print axioms guard_sign_in_chart
#print axioms actual_guard_strips


end MAIS.CoinLine.ParityChart
