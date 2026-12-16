import MAISO4GramShift
/-! # Global lower control of the pair's nonlinear remainder -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r x y z t a g b : ℝ} {p : Chart}

theorem core_lower (h : Admissible q K) (hs : Smooth a g b t) :
    ref q + slope q*(a+g)+q/100*penalty (a-A q) (b-B q)-q^2*K*(g+A q)^2 ≤
    core q a g b := by
  have hn : NearRow a g b 0 := by
    intro v _
    rw [zero_mul,zero_add]
    exact ⟨hs.1, by linarith [hs.2.1,abs_nonneg t],by linarith [hs.2.2.1,abs_nonneg t]⟩
  have hu : q ≤ 1 := by linarith [h.hu]
  have ht := pair_strong h.toReference hn
  rw [L_zero h.hq.le hu,core_exact h.hq.le hu
      (show 0 < a by linarith [show 1/2 ≤ a from hs.1.1.1])
      (show g < 0 by linarith [show g ≤ -1/2 from hs.1.2.2.1])
      (by linarith [hs.2.1,abs_nonneg t]) (by linarith [hs.2.2.1,abs_nonneg t])
      (by linarith [hs.2.2.2,abs_nonneg t])] at ht
  simpa only [off,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using ht

theorem paired_lower (h : Admissible q K)
    (hs : Smooth (A q+r*x) (-A q+r*y) (B q+r*z) (r*t)) :
    ref q + slope q*r*(x+y)+r^2*(q/100*(x^2+z^2)-q^2*K*y^2+curvature q*t^2*sigma q) +
      r^3*ripple q r x y z t ≤ pairScaled q r x y z t := by
  rw [pair_exact h.toRegular x y z t hs]
  have he := core_lower h hs
  unfold penalty at he
  linarith only [he]

theorem absorb (h : Admissible q K) (s : Sample q r p) :
    q/1000*mass p-r^2*radii p^2*q ≤ q/100*mass p-2*q^2*K*(p 2)^2+
      slope q*(excess p/A q) := by
  have hx : 0 ≤ mass p := by unfold mass; positivity
  have hy := sq_nonneg (r*radii p)
  rw [mul_pow] at hy
  obtain ⟨ha,hb⟩ := s.excess_le h
  have hr := mul_le_mul_of_nonpos_left ha h.sl.le
  have ht := mul_le_mul_of_nonneg_right h.ds (show 0 ≤ 4*mass p+2*r^2*radii p^2 by positivity)
  have hk := mul_le_mul_of_nonneg_left hb (show 0 ≤ q^2*K from mul_nonneg (sq_nonneg q) h.hk)
  have hf := mul_le_mul_of_nonneg_right h.ht (mul_nonneg h.hq.le (add_nonneg hx hy))
  linarith only [hr,ht,hk,hf,mul_le_mul_of_nonneg_right h.hu (mul_nonneg h.hq.le hx),
    mul_le_mul_of_nonneg_right h.hu (mul_nonneg h.hq.le hy),mul_nonneg h.hq.le hx,
    mul_nonneg h.hq.le hy]

#print axioms paired_lower
#print axioms absorb

end
end MAIS.O4.Endpoint
