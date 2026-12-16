import MAISO4Orientation

/-! # The constrained quadratic problem in actual cross-Gram coordinates
The nuisance biases of the pair are already centered out. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q z g t : ℝ}

def tail (q g t b : ℝ) := (1-q)*pos2 q g t b + q/4*off q (g+t) b ^ 2
def iso (q : ℝ) := sigma q * (curvature q+q)
def rate (q : ℝ) := 4*slope q+2*iso q+tailLoss q
def Q (q g t u b : ℝ) :=
  slope q*(g+t)^2+iso q*(g^2+t^2)+(1-q)*pos2 q g t b + q*base (1+u) (off q (g+t) b)
def mag (g t : ℝ) := -(g+t)/2

theorem tail_lower (hq : 0 < q) (hu : q ≤ 1/4096) (g t b : ℝ) :
    mag g t ^ 2 * tailLoss q ≤ tail q g t b ∧
    (mag g t ^ 2 * tailLoss q = tail q g t b → 0 ≤ mag g t ∧ b = mag g t * offset q) := by
  let z := mag g t
  have he : g+t = -2*z := by unfold z mag;ring
  have h₁ : q < 1 := by linarith
  obtain ⟨_,_,h₀⟩ := offset_spec hq h₁
  change z^2*tailLoss q ≤ _ ∧ (z^2*tailLoss q = _ → 0 ≤ z ∧ b=z*offset q)
  rcases le_or_gt 0 z with hz|hz
  · have hp := pos_contact q (offset q) b hz he
    have hh : z^2*tailLoss q + q/4*(b-z*offset q)^2 ≤ tail q g t b := by
      unfold tailLoss tail off
      rw [he]
      unfold equation at h₀
      linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h₁.le),
        congrArg (fun x => z*(b-z*offset q)*x) h₀]
    refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) hh,fun hx => ⟨hz,?_⟩⟩
    by_contra h
    linarith only [hh,hx,mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
  · have hp := orientation hq hu (neg_pos.mpr hz).le
      (show g+t=2*(-z) by linarith only [he]) b
    have hh : z^2*tailLoss q < tail q g t b := by
      have hs : q^3/4 < q/128 := by
        nlinarith only [hq,mul_lt_mul_of_pos_left (show q^2 < 1/32 by nlinarith) hq]
      have he' : off q (g+t) b = b+q*(-z) := by rw [off,he];ring
      rw [tail,he']
      linarith only [hp,mul_lt_mul_of_pos_left ((tail_upper hq h₁).trans_lt hs)
        (sq_pos_of_ne_zero hz.ne)]
    exact ⟨hh.le,fun hx => False.elim (hh.ne hx)⟩

theorem Q_split (q g t u b : ℝ) :
    Q q g t u b - mag g t^2*rate q =
    iso q/2*(g-t)^2 + q/3*(u+3*off q (g+t) b/2)^2 +
      (tail q g t b-mag g t^2*tailLoss q) := by
  unfold Q mag rate tail base
  ring

theorem Q_opt (hq : 0 < q) (hu : q ≤ 1/4096) (hi : 0 < iso q) (g t u b : ℝ) :
    mag g t^2*rate q ≤ Q q g t u b ∧
      (Q q g t u b = mag g t^2*rate q →
       0 ≤ mag g t ∧ g = -(mag g t) ∧ t = -(mag g t) ∧
       b=mag g t*offset q ∧ u=mag g t*height q) := by
  obtain ⟨h,h'⟩ := tail_lower hq hu g t b
  have ha := mul_nonneg (by positivity : 0 ≤ iso q/2) (sq_nonneg (g-t))
  have hb := mul_nonneg (by positivity : 0 ≤ q/3) (sq_nonneg (u+3*off q (g+t) b/2))
  have he := Q_split q g t u b
  refine ⟨by linarith only [ha,hb,he,h],?_⟩
  intro hh
  obtain ⟨hz,hz'⟩ := h' (by linarith only [ha,hb,he,h,hh])
  have ht : g = t := by
    by_contra hn
    linarith only [hb,he,h,hh,mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  have hv : u+3*off q (g+t) b/2 = 0 := by
    by_contra hn
    linarith only [ha,he,h,hh,mul_pos hq (sq_pos_of_ne_zero hn)]
  refine ⟨hz,?_,?_,hz',?_⟩
  · unfold mag; linarith only [ht]
  · unfold mag; linarith only [ht]
  · rw [hz'] at hv
    unfold off mag at hv
    unfold height mag
    linarith only [hv]

theorem Q_winner (q : ℝ) : Q q (-1) (-1) (height q) (offset q) = rate q := by
  unfold Q rate tailLoss height base off
  ring

#print axioms Q_opt
#print axioms Q_winner

end
end MAIS.O4.Endpoint
