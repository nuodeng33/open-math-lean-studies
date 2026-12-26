module

public import PairBBound.Scaled

/-! PAIR-CHARTS. A uniform square-root bound through the zero-column stratum of the reciprocal chart. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}

variable {M : ℝ}

def stepSize (M : ℝ) := 49+8*M

def bound (M : ℝ) := 6+(14+48*M)*stepSize M

theorem close_zero (hd : 0 < δ) (hs : δ ≤ 1) (hr : δ ≤ R) (hw : 1/2 ≤ |P.w|)
    (hu : |P.w| ≤ 2) (hh : |P.h| ≤ 1) (hj : |P.j| ≤ 1)
    (h : R*|P.first X-ℓ*x| ≤ δ^2) (g : R*|P.second X Z z-ℓ*y| ≤ δ^2)
    (k : R*|P.third X Z z-ℓ*z| ≤ δ^2)
    (hm : |P.k+2*P.w*Z| ≤ M) (hn : |P.m+2*P.w*X| ≤ M)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ M) (hsmall : |2*x*P.q| ≤ 1/2) :
    ∃ X' Z' z' b : ℝ, P.first X' = b*x ∧ P.second X' Z' z' = b*y ∧ P.third X' Z' z' = b*z' ∧
      |X'-X| ≤ bound M*δ ∧ |Z'-Z| ≤ bound M*δ ∧ |z'-z| ≤ bound M*δ := by
  have hr' := hd.trans_le hr
  have nw := abs_pos.mp (by linarith : 0 < |P.w|)
  have hM := (hr'.trans_le hR).le
  have hδ : 1 ≤ stepSize M := by unfold stepSize;linarith
  have hp : 0 < stepSize M * δ := mul_pos (by linarith) hd
  have hres := P.scaled_third hd hs hr hw hu hh h g k hm hn
  have hδ' : stepSize M*δ^2 ≤ (stepSize M*δ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨s,t,hs',ht,ha,hb,hc⟩ := P.exact_shift hr'.ne' nw (P.first_toX nw x ℓ)
    (P.second_toZ nw x y z ℓ) hp (hres.trans hδ') hsmall
  refine ⟨_,_,_,_,ha,hb,hc,?_,?_,?_⟩
  all_goals
    obtain ⟨u',v',q',a'⟩ := P.uvw hr' hw hh hj hx hy
    have mt : |t| ≤ (4+24*M)*(stepSize M*δ) :=
      ht.trans (mul_le_mul_of_nonneg_right (by linarith only [a',hR]) hp.le)
    have sx := mul_le_mul hs' u' (abs_nonneg _) hp.le
    have sy := mul_le_mul hs' v' (abs_nonneg _) hp.le
    have tq := mul_le_mul mt q' (abs_nonneg _) (by positivity)
    have hx' := unscale hd hr (by norm_num) (P.scaled_toX hr' hw h)
    have hy' := unscale hd hr (by norm_num) (P.scaled_toZ hr' hw hh h g)
    unfold bound
  · rw [add_sub_right_comm]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    nlinarith only [hx',sx,hp,hd,mul_nonneg hM hp.le]
  · rw [add_sub_right_comm,add_sub_right_comm (P.toZ _ _ _ _)]
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [hy',sy,tq]
  rw [add_sub_cancel_left]
  nlinarith only [mt,hd,hp,mul_nonneg hM hp.le]

end Mixed

end
end MultiplicationBudget.PairBBound
