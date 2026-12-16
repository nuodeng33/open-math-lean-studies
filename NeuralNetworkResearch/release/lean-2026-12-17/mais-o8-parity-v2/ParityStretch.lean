import ParityChord
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

def Drifts (d K : ℝ) :=
  ∀ {η s : ℝ} {Y : ℕ → State} {l r : ℕ} {M : ℝ}, 0 < η → motion η Y →
    s=1 ∨ s= -1 → l ≤ r → Solid s Y l r → 0 ≤ M → (∀ n, l ≤ n → n < r → |a (Y n)| ≤ M) →
    d*(clock η Y r - clock η Y l) - K*(η*M) ≤ s*grad0 (Y r)-s*grad0 (Y l)

theorem data_drift : ∃ d : ℝ, 0 < d ∧ ∃ K : ℝ, 0 < K ∧ Drifts d K := by
  have hδ : 0 < runway^2/4 := by have := runway_pos;positivity
  obtain ⟨d,hd,K,hK,h⟩ := Drift.drift (Finset Site) margin_pos hδ (by norm_num : (0:ℝ) ≤ 1000000)
  refine ⟨d,hd,K,hK,?_⟩
  intro η s Y l r M he hy hs hl ht hm hb
  apply h (clock η Y) (fun n => s*grad0 (Y n)) (maskAt Y) (η*M) l r hl
  refine ⟨clock_mono he Y,mul_nonneg he.le hm,?_,?_,?_⟩
  · intro i hi hj
    rw [tick]
    exact mul_le_mul_of_nonneg_left (hb i hi hj) he.le
  · intro i j _ hij _
    have hf := abs_le.mp (base_travel he hy hij)
    rcases hs with e|e <;> rw [e] <;> linarith
  · intro i j hi hij hj
    exact chord_gain he hy hs hij fun k h1 h2 => ht k (hi.trans h1) (h2.trans_le hj)

theorem curvature_pos_tail {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∀ᶠ n in atTop, 0 ≤ curvature η (Y n) := by
  have hh : ∀ᶠ n in atTop, ∀ i : Site,
      0 ≤ bend (label i * (a (Y n) * max (g (u (Y n)) i) 0)) := by
    apply eventually_all.mpr
    intro i
    have ht := (ha.mul ((g_limit hu i).max (tendsto_const_nhds (x:=(0:ℝ))))).const_mul (label i)
    rw [zero_mul,mul_zero] at ht
    exact (bend_zero.comp ht).eventually (le_mem_nhds (by norm_num))
  filter_upwards [hh] with n hn
  unfold curvature
  apply mul_nonneg he.le
  exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le (sq_nonneg _)) (hn i)

theorem peak {Y : ℕ → State} {η Z : ℝ} (he : 0 < η) {l j : ℕ} (hl : l ≤ j)
    (h : ∀ i, l ≤ i → i < j → |a (Y (i+1))| - |a (Y i)| ≤ Z) :
    η*(|a (Y j)|^2-|a (Y l)|^2) ≤
      2*Z*(clock η Y j-clock η Y l + η*(|a (Y j)| - |a (Y l)|)) := by
  let F := fun i => η*|a (Y i)|^2
  let G := fun i => 2*Z*(clock η Y i + η*|a (Y i)|)
  have hb : F j-F l ≤ G j-G l := by
    apply chain_le hl
    intro i hi hi'
    have hd := mul_le_mul_of_nonneg_right (h i hi hi')
      (mul_nonneg he.le (abs_nonneg (a (Y (i+1)))))
    have hm := mul_nonneg he.le (sq_nonneg (|a (Y (i+1))| - |a (Y i)|))
    unfold F G
    linarith [congrArg (fun t => Z*t) (tick η Y i)]
  unfold F G at hb
  linarith

theorem tiny_step {d K : ℝ} (hd : 0 < d) (_hk : 0 < K) :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), K*η^2*(3*d+2*K) < d := by
  have ht : Continuous (fun x : ℝ => K*x^2*(3*d+2*K)) := by fun_prop
  exact (ht.tendsto 0).eventually (gt_mem_nhds (by simpa using hd))

end MAIS.CoinLine.Parity
