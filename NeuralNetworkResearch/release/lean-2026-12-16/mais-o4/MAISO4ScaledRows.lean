import MAISO4Curvature
/-! # Scaled rows at fixed positive q -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r a g t b u : ℝ}

/-- A smooth core neighborhood, only used for fixed q. -/
def Smooth (a g b t : ℝ) :=
  Shell a g b ∧ |t| < b ∧ g+b+|t| < 0 ∧ |t| < a+g+b

theorem Smooth.exact (h : Regular q K) (hh : Smooth a g b t) :
    L q a g t (b-t*(q/2)) = core q a g b+bb q a g b*t^2*sigma q+
      cc q a g b*t^3*kappa q+dd q a g*t^4*kurt q := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hh.1.1.1
  have hg : g < 0 := lt_of_le_of_lt hh.1.2.2.1 (by norm_num : (-1:ℝ)/2<0)
  have hu : q ≤ 1 := by linarith [h.hu]
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      0 ≤ t*x+(b-t*(q/2)) ∧ g+(t*x+(b-t*(q/2))) ≤ 0 ∧
      0 ≤ a+g+(t*x+(b-t*(q/2))) := by
    have hb : |t*(x-q/2)| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_le];constructor <;> linarith [hx.1,hx.2,h.hq])
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    exact ⟨by linarith [hh.2.1],by linarith [hh.2.2.1],by linarith [hh.2.2.2]⟩
  simpa only [add_sub_cancel] using L_exact h.hq.le hu ha hg t (b-t*(q/2)) he

def pairScaled (q r x y z t : ℝ) :=
  L q (A q+r*x) (-A q+r*y) (r*t) ((B q+r*z)-r*t*(q/2))

theorem pair_exact (h : Regular q K) (x y z t : ℝ)
    (he : Smooth (A q+r*x) (-A q+r*y) (B q+r*z) (r*t)) :
    pairScaled q r x y z t = core q (A q+r*x) (-A q+r*y) (B q+r*z) +
      r^2*curvature q*t^2*sigma q + r^3*ripple q r x y z t := by
  have hu : 0 < A q+r*x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) he.1.1.1
  have hv : -A q+r*y < 0 := lt_of_le_of_lt he.1.2.2.1 (by norm_num : (-1:ℝ)/2<0)
  rw [pairScaled,he.exact h,bb_identity _ _ _ _ _ _ _ x y z r h.pos
    (neg_neg_of_pos h.pos) hu hv rfl rfl rfl]
  unfold curvature ripple
  ring

def soloScaled (q r g t u b : ℝ) :=
  L q (1+r*u) (r*g) (r*t) (r*b)
def baseQ (q g t u b : ℝ) :=
  (1-q)*pos2 q g t b + q*(base (1+u) (off q (g+t) b)+(g^2+t^2)*sigma q)

theorem solo_exact (h : Regular q K) (hr : 0 ≤ r) (u b g t : ℝ)
    (hh : |r*u|+|r*b|+|r*g|+|r*t| < 1) :
    soloScaled q r g t u b = r^2*baseQ q g t u b + r^3*q*J (1+r*u)*neg3 q g t b := by
  have ha : 0 < 1+r*u := by linarith [neg_le_abs (r*u),abs_nonneg (r*b),abs_nonneg (r*g),abs_nonneg (r*t)]
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      0 ≤ 1+r*u+(r*g*y+(r*t*x+r*b)) := by
    have hc (a z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : -(a*z) ≤ |a| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_of_nonneg hz.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hz.2
    linarith only [hh,neg_le_abs (r*u),neg_le_abs (r*b),hc (r*t) x hx,hc (r*g) y hy]
  rw [soloScaled,single_exact h.hq.le (by linarith [h.hu]) ha he,pos_scale hr,neg_scale hr]
  unfold baseQ base off
  ring

#print axioms pair_exact
#print axioms solo_exact

end
end MAIS.O4.Endpoint
