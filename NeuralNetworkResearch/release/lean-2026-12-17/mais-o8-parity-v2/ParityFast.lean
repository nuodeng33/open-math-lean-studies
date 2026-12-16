import ParityWindow

/-! In the central curvature strip, recurrent reversals force a fast tail.
    This implication is pointwise, before any exceptional set argument. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

private theorem guard {x y z p q η θ : ℝ}
    (h : |z-(p*y+q*x)| ≤ η*(|x|/2))
    (hp : |p-1| ≤ θ/8) (hq : |q| ≤ θ/8) (he : η ≤ θ/4)
    (ht : θ ≤ 1/2) (hy : y ≠ 0) (hx : θ * |x| ≤ |y|) :
    (0 < z ↔ 0 < y) ∧ θ * |y| ≤ |z| := by
  have hp' := mul_le_mul_of_nonneg_right (hp.trans
    (by linarith : θ/8 ≤ 1/8)) (abs_nonneg y)
  have hq' := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
  rw [←abs_mul,abs_le] at hp' hq'
  rw [abs_le] at h
  have he' := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  have hz : |z-y| ≤ |y|/2 := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg y]
  have hy' := abs_pos.mpr hy
  constructor
  · by_contra hh
    have hm : 0 < z ↔ ¬0 < y := by tauto
    linarith [crossing_estimate hm]
  · have hd := abs_add_le (y-z) z
    rw [sub_add_cancel,abs_sub_comm y z] at hd
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg y)]

def Fast (θ : ℝ) (Y : ℕ → State) :=
  ∀ᶠ n in atTop, |a (Y (n+1))| < θ * |a (Y n)|

theorem fast_of_strip {η θ : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hb : η ≤ θ/4) (ht : θ ≤ 1/2)
    {Y : ℕ → State} (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hw : ∀ᶠ n in atTop, |curvature η (Y n) - 1| ≤ θ/8) : Fast θ Y := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hw
  have hs (n : ℕ) (hn : k ≤ n) (hx : θ * |a (Y n)| ≤ |a (Y (n+1))|) :
      (0 < a (Y (n+2)) ↔ 0 < a (Y (n+1))) ∧
        θ * |a (Y (n+1))| ≤ |a (Y (n+2))| := by
    apply guard (two_step he he' hy n) _ (hk n hn) hb ht (ha _) hx
    rw [show 2-curvature η (Y (n+1))-1 = -(curvature η (Y (n+1))-1) by ring,abs_neg]
    exact hk (n+1) (hn.trans (Nat.le_succ n))
  filter_upwards [eventually_ge_atTop k] with n hn
  by_contra! h
  have hi (m : ℕ) (hm : n ≤ m) : θ * |a (Y m)| ≤ |a (Y (m+1))| := by
    induction m,hm using Nat.le_induction with
    | base => exact h
    | succ m hm ih => exact (hs m (hn.trans hm) ih).2
  obtain ⟨m,hm,hf⟩ := hr (n+1)
  cases m with
  | zero => omega
  | succ m =>
    have hm' := Nat.le_of_succ_le_succ hm
    have hno := (hs m (hn.trans hm') (hi m hm')).1
    change 0 < a (Y (m+2)) ↔ ¬ 0 < a (Y (m+1)) at hf
    tauto

theorem fast_of_limit {η θ : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hb : η ≤ θ/4) (ht : θ ≤ 1/2)
    {Y : ℕ → State} (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hq : |limitQ η U - 1| < θ/8) : Fast θ Y :=
  fast_of_strip he he' hb ht hy ha hr
    (((curvature_limit η hz hu).sub_const 1).abs.eventually (ge_mem_nhds hq))

end MAIS.CoinLine.Parity
