import MAISO4Tangent
/-! # Joint lower bound: both pair rows, singleton, determinant, and coherence -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r : ℝ} {p : Chart}

def headQ (q : ℝ) (p : Chart) := Q q (p 5) (p 6) (p 7) (p 8) + q/1000*mass p
def lower (q r : ℝ) (p : Chart) :=
   ripple q r (p 0) (p 2) (p 3) (p 5) +
   ripple q r (p 1) (p 2) (p 4) (p 6) +
   q*J (1+r*p 7)*neg3 q (p 5) (p 6) (p 8) +
   slope q*correction q r p - r*radii p^2*q

def floorC (q r : ℝ) (p : Chart) :=
  lower q r p + alpha q*p 7 + rate q*capCorrection q r p

def Interior (q r : ℝ) (p : Chart) :=
  Smooth (A q+r*p 0) (-A q+r*p 2) (B q+r*p 3) (r*p 5) ∧
  Smooth (A q+r*p 1) (-A q+r*p 2) (B q+r*p 4) (r*p 6) ∧
  |r*p 7|+|r*p 8|+|r*p 5|+|r*p 6| < 1

set_option maxHeartbeats 500000 in
theorem Sample.expand (h : Admissible q K) (s : Sample q r p) (hp : Interior q r p) :
    P q 1 + r^2*headQ q p+r^3*lower q r p ≤ P q (1-r^2) := by
  rw [s.risk,h.exact,solo_exact h.toRegular s.pos.le _ _ _ _ hp.2.2]
  have ha := paired_lower h hp.1
  have hb := paired_lower h hp.2.1
  have hc := mul_le_mul_of_nonneg_left (absorb h s) (sq_nonneg r)
  have hd := congrArg (fun x => slope q*r*x) (s.aperture_id h)
  unfold aperture at hd
  unfold headQ Q iso lower baseQ
  unfold mass at hc ⊢
  linarith only [ha,hb,hc,hd]

theorem Sample.floor (h : Admissible q K) (s : Sample q r p) (hp : Interior q r p) :
    P q 1 + alpha q*r^2+r^3*floorC q r p ≤ P q (1-r^2) := by
  refine le_trans ?_ (s.expand h hp)
  have he := mul_le_mul_of_nonneg_right (s.magnitude h) h.hr.le
  have hx := he.trans (Q_opt h.hq h.hu h.hi (p 5) (p 6) (p 7) (p 8)).1
  have hm : 0 ≤ q/1000*mass p := by have := h.hq;unfold mass;positivity
  unfold headQ floorC alpha
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg r),mul_nonneg (sq_nonneg r) hm]

#print axioms Sample.expand
#print axioms Sample.floor

end
end MAIS.O4.Endpoint
