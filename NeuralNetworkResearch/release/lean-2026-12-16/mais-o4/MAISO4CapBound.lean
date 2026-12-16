import MAISO4Upper
/-! # A uniform envelope for actual optima, not just the test path -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {q K : ℝ}

theorem path_envelope (h : Admissible q K) : ∀ᶠ r in small,
    P q (1-r^2) ≤ P q 1 + alpha q*r^2+r^3*upper q K r (turn q r) := by
  have ht := turn_limit q
  have ha := h.neighborhood (a := fun r : ℝ => A q+r*0) (g := fun r => -A q+r*(A q*r))
    (b := fun r => B q+r*0) (t := fun r => r*(-turn q r))
    (f:=small) (by simpa using (tendsto_const_nhds (x:=A q) (f:=small)))
    (by simpa using (tendsto_const_nhds (x:=-A q)).add (tend_q.mul (tend_q.const_mul (A q))))
    (by simpa using (tendsto_const_nhds (x:=B q) (f:=small)))
    (by simpa using tend_q.mul ht.neg)
  have hu : Tendsto (fun r => 1+r*turn q r*height q) small (𝓝 1) := by
    simpa using (((tend_q.mul ht).mul_const (height q)).const_add (1:ℝ))
  have hh : Tendsto (fun r => |r*(turn q r*height q)| + |r*(turn q r*offset q)|+
        |r*(-turn q r)| + |r*(-turn q r)|) small (𝓝 0) := by
    have he := (tend_q.mul ht.neg).abs
    simpa using ((((tend_q.mul (ht.mul_const (height q))).abs.add
     (tend_q.mul (ht.mul_const (offset q))).abs).add he).add he)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds h.radius),
    hu.eventually (lt_mem_nhds zero_lt_one),
    (tend_q.div_const (Real.sqrt 2)).eventually
      (gt_mem_nhds (show (0:ℝ)/Real.sqrt 2 < 1/2 by norm_num)),
    ha,hh.eventually (gt_mem_nhds zero_lt_one)] with r hr hd hp hr' he hj
  exact upper_bound h hr hd (turn_sq h r) hp.le hr'.le he hj

def budget (q : ℝ) := alpha q+1

theorem caps (h : Admissible q K) : ∀ᶠ r in small,
    P q (1-r^2) ≤ 2*ref q + budget q * r^2 ∧ P q (1-r^2) < q^2/3 ∧ r ∈ Ioo (0:ℝ) 1 := by
  have hc : Tendsto (fun r => 2*ref q + budget q*r^2) small (𝓝 (2*ref q)) := by
    simpa using (((tend_q.pow 2).const_mul (budget q)).const_add (2*ref q))
  have hf : Tendsto (fun r => r*upper q K r (turn q r)) small (𝓝 0) := by
    simpa using tend_q.mul (upper_limit h)
  filter_upwards [path_envelope h, hc.eventually (gt_mem_nhds (strict_benchmark h.toReference)),
    hf.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin,
    tend_q.eventually (gt_mem_nhds zero_lt_one)] with r hr he hx hp ht
  rw [h.exact] at hr
  have hz : P q (1-r^2) ≤ 2*ref q + budget q*r^2 := by
    unfold budget
    linarith only [hr,mul_le_mul_of_nonneg_left hx.le (sq_nonneg r)]
  exact ⟨hz,hz.trans_lt he,hp,ht⟩

#print axioms path_envelope
#print axioms caps

end
end MAIS.O4.Endpoint
