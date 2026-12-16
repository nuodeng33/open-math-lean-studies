import MAISO4ChartLimit
/-! # No symmetry assumption: every optimizer subsequence selects the same correction -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {q K : ℝ} {r : ℕ → ℝ} {x : ℕ → Chart} {p : Chart}

set_option maxHeartbeats 700000 in
theorem Approach.ripple_tends (h : Admissible q K) (t : Approach q r x p)
    (a b c d : Fin 9) :
    Tendsto (fun i => ripple q (r i) (x i a) (x i b) (x i c) (x i d)) atTop
      (𝓝 (ripple q 0 (p a) (p b) (p c) (p d))) := by
  have ht := tendsto_pi_nhds.mp t.toPoint
  simpa only [Function.comp_def] using (ripple_cont h.pos (p a) (p b) (p c) (p d)).tendsto.comp (t.zero.prodMk_nhds
    ((ht a).prodMk_nhds ((ht b).prodMk_nhds ((ht c).prodMk_nhds (ht d)))))

set_option maxHeartbeats 500000 in
theorem Approach.lower_tends (h : Admissible q K) (t : Approach q r x p) :
    Tendsto (fun i => lower q (r i) (x i)) atTop (𝓝 (lower q 0 p)) := by
  have ht := tendsto_pi_nhds.mp t.toPoint
  have hn : Continuous (fun z : Chart => neg3 q (z 5) (z 6) (z 8)) := by fun_prop
  have hc : ContinuousAt (fun z : ℝ × Chart => correction q z.1 z.2) (0,p) := by
    unfold correction bend
    fun_prop (disch := simp [h.pos.ne'])
  have hr : Continuous (fun z : Chart => radii z) := by unfold radii gapSum;fun_prop
  have hj : ContinuousAt J (1+0*p 7) := by unfold J; fun_prop (disch := simp)
  have hu := hj.tendsto.comp ((t.zero.mul (ht 7)).const_add 1)
  exact ((((t.ripple_tends h 0 2 3 5).add (t.ripple_tends h 1 2 4 6)).add
      ((hu.const_mul q).mul ((hn.tendsto p).comp t.toPoint))).add
      ((hc.tendsto.comp (t.zero.prodMk_nhds t.toPoint)).const_mul (slope q))).sub
      ((t.zero.mul (((hr.tendsto p).comp t.toPoint).pow 2)).mul_const q)

set_option maxHeartbeats 500000 in
theorem Approach.best (h : Admissible q K) (t : Approach q r x p) : headQ q p ≤ alpha q := by
  have hc : Continuous (headQ q) := by unfold headQ Q mass base off;fun_prop
  have he := ((hc.tendsto p).comp t.toPoint).add (t.zero.mul (t.lower_tends h))
  have hu := (t.zero.mul ((upper_limit h).comp t.toCap)).const_add (alpha q)
  have hh : headQ q p + 0*lower q 0 p ≤ alpha q+0*beta q := by
    refine le_of_tendsto_of_tendsto he hu ?_
    filter_upwards [t.inside h,t.toCap.eventually (path_envelope h)] with i hi hj
    change headQ q (x i) + r i*lower q (r i) (x i) ≤
       alpha q+r i*upper q K (r i) (turn q (r i))
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (t.hyp i).pos)).mp
    linarith only [(t.hyp i).expand h hi,hj]
  simpa using hh

set_option maxHeartbeats 500000 in
theorem Approach.selected (h : Admissible q K) (t : Approach q r x p) :
    p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = -rho q ∧
    p 6 = -rho q ∧ p 7 = rho q*height q ∧ p 8 = rho q*offset q := by
  obtain ⟨hl,hs⟩ := constrained_Q h.toRegular (u:=p 7) (b:=p 8) (t.feasible h)
  have hb := t.best h
  unfold headQ at hb
  have hm : 0 ≤ mass p := by unfold mass; positivity
  have hx := hs (by linarith only [hb,mul_nonneg (div_nonneg h.hq.le (by norm_num : (0:ℝ)≤1000)) hm])
  have hz : mass p ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [hl,hb] :
    q/1000*mass p ≤ 0) (by linarith [h.hq])
  unfold mass at hz
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 3),sq_nonneg (p 4)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 3),sq_nonneg (p 4)]
  have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 4)]
  have h4 : p 4 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 3)]
  have ha := t.capshift
  unfold aperture at ha
  exact ⟨h0,h1,by linarith only [ha,h0,h1],h3,h4,hx⟩

#print axioms Approach.selected

end
end MAIS.O4.Endpoint
