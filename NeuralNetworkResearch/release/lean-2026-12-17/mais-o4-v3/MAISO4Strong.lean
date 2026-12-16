import MAISO4Centering
import MAISO4Support

/-! # Strong row bounds independent of the cap, including the clipping boundary -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {q K a g b t : ℝ}

theorem gap_bound (x z : ℝ) : (x^2+z^2)/32 ≤ gap x z := by
  unfold gap
  linarith only [sq_nonneg (6*x+10*z),sq_nonneg x,sq_nonneg z]

theorem sig_floor (hq : 0 < q) (hu : q ≤ 1/4096) : 8*q/25 ≤ sigma q := by
  unfold sigma
  nlinarith

structure Reference (q K : ℝ) : Prop where
  hq : 0 < q
  hu : q ≤ 1/4096
  hk : 0 ≤ K
  ht : q*K ≤ 1/256
  hK : Quadratic K
  root : Shell (A q) (-A q) (B q)
  bias : 0 < B q
  balance : da q (A q) (-A q) (B q) = slope q ∧ db q (A q) (-A q) (B q) = 0
  ds : -q^2/5 ≤ slope q

theorem references : ∃ K : ℝ, ∀ᶠ q in small, Reference q K := by
  obtain ⟨K,hk,hK⟩ := quadratic
  refine ⟨K,?_⟩
  have hlim : Tendsto (fun q => q*K) small (𝓝 0) := by simpa using tend_q.mul_const K
  filter_upwards [branch,stationary,tend_q.eventually (gt_mem_nhds
      (show (0:ℝ)<1/4096 by norm_num)),
      hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/256 by norm_num)),
      A_limit.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num)),
      A_limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      B_limit.eventually (gt_mem_nhds zero_lt_one),
      slope_limit.eventually (lt_mem_nhds (show (-1:ℝ)/5 < -1/6 by norm_num))] with
      q h hh hu ht hl hr hb he
  change 1/2 < A q at hl
  change A q < 2 at hr
  change B q < 1 at hb
  change -1/5 < slope q/q^2 at he
  have hp := h.1
  have hd := h.2.2.2.1
  refine ⟨hp,le_of_lt hu,hk,le_of_lt ht,hK,?_,hd,hh,?_⟩
  · exact ⟨⟨hl.le,by change -2 ≤ -A q;linarith,by change -1 ≤ B q;linarith⟩,
      hr.le,by change -A q ≤ -1/2;linarith,hb.le⟩
  · linarith only [(lt_div_iff₀ (sq_pos_of_pos hp)).mp he]

def off (q t b : ℝ) := t*(q/2)+b
def penalty (x z : ℝ) := x^2+z^2

def NearRow (a g b t : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, Shell a g (t*x+b) ∧ -1/1024 ≤ t*x+b ∧ g+(t*x+b) ≤ 0

theorem pair_contact (h : Reference q K) (hn : NearRow a g b t) :
    let u := a-A q
    let v := g+A q
    let w := off q t b-B q
    ref q + slope q*(a+g) + q*(1-q)*(gap u w+(255/256)*t^2*sigma q) -
      q^2*K*(u^2+v^2+w^2+t^2*sigma q) ≤ L q a g t b := by
  intro u v w
  let C := ref q + slope q*(a+g)+q*(1-q)*gap u w-q^2*K*(u^2+v^2+w^2)
  let D := q*(1-q)*(u*t+2*(255/256)*t*w)-q^2*K*(2*t*w)
  let E := q*(1-q)*(255/256)*t^2-q^2*K*t^2
  have hq := h.hq
  have hu : q ≤ 1 := by linarith only [h.hu]
  have he : C+E*sigma q ≤ L q a g t b := by
    rw [←center_two hq.le hu _ D _]
    refine integral_mono_ae (coordinate_integrable _ (by fun_prop))
      (coordinate_integrable _ (by fun_prop)) ?_
    filter_upwards [coordinateLaw_ae_unit (1-q)] with x hx
    obtain ⟨hs,hw,ht⟩ := hn x hx
    have hi := contact h.hK h.root hs h.bias.le hw ht hq.le hu
    rw [h.balance.1,h.balance.2] at hi
    refine le_trans ?_ hi
    unfold C D E u v w ref off gap Deviation slope
    exact le_of_eq (by ring)
  unfold C E at he
  linarith only [he]

theorem pair_strong (h : Reference q K) (hn : NearRow a g b t) :
    ref q + slope q*(a+g) + q/100*penalty (a-A q) (off q t b-B q)
      + (3/10)*q^2*t^2 - q^2*K*(g+A q)^2 ≤ L q a g t b := by
  have hq := h.hq
  have ha : 0 ≤ q*(1-q) := mul_nonneg hq.le (by linarith only [h.hu])
  have hp : q/100 ≤ q*(1-q)/32-q^2*K := by
    nlinarith only [hq,h.hu,h.ht]
  have hx : 3/10*q^2 ≤ (q*(1-q)*(255/256)-q^2*K)*sigma q := by
    have hs : 0 ≤ sigma q := le_trans (by positivity) (sig_floor hq h.hu)
    have hc : (19/20)*q ≤ q*(1-q)*(255/256)-q^2*K := by nlinarith only [hq,h.hu,h.ht]
    linarith only [mul_le_mul hc (sig_floor hq h.hu) (by positivity) ((by positivity : 0 ≤ 19/20*q).trans hc),
      sq_nonneg q]
  refine le_trans ?_ (pair_contact h hn)
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_right hp
      (show 0 ≤ (a-A q)^2+(off q t b-B q)^2 by positivity),
    mul_le_mul_of_nonneg_right hx (sq_nonneg t),
    mul_le_mul_of_nonneg_left (gap_bound (a-A q) (off q t b-B q)) ha]

#print axioms references
#print axioms pair_strong

end
end MAIS.O4.Endpoint
