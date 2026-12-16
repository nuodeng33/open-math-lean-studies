import ParityBound
/-! Bounded separator: in particular neither convergence of the parameters
nor endpoint balance nor a rate of approach is assumed. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology

theorem read_increment {η M : ℝ} (he : 0 < η) (hM : 0 < M) {S : State}
    (h : ∀ i : Site, |g (u S) i| ≤ M) :
    |a (update L eps η S) - a S| ≤ η*M ∧
    |a (update L eps η S) - a S| ≤ η*M*diss S := by
  let I := live L (u S)
  let R := ∑ i ∈ I, Mixed.residual eps S i
  have hb : R ≤ 1 := res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S)
  have hd : R ≤ diss S := sum_le_sum fun i _ => flux_lower S i
  have hh : |a (update L eps η S) - a S| ≤ η*M*R := by
    change |a S + η * (∑ i ∈ I, flow S i * g (u S) i) - a S| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    apply le_trans (abs_sum_le_sum_abs _ _)
    unfold R
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_flow,mul_comm M]
    exact mul_le_mul_of_nonneg_left (h i) (res_pos input.2.2.1 input.2.2.2.1.le S i).le
  have heM := (mul_pos he hM).le
  exact ⟨hh.trans (mul_le_of_le_one_right heM hb),hh.trans (mul_le_mul_of_nonneg_left hd heM)⟩

theorem read_control {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) {M : ℝ} (hM : 0 < M)
    (hg : ∀ n (i : Site), |g (u (Y n)) i| ≤ M) (n : ℕ) :
    a (Y n) ≤ max (a (Y 0)) (1 + η*M) + M * (ts Y n - ts Y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1,h2⟩ := read_increment he hM (hg n)
    rw [← hy n] at h1 h2
    rcases le_or_gt (a (Y n)) 1 with hn|hn
    · have h0 := increasing_sep he hy ha (Nat.zero_le (n+1))
      exact le_add_of_le_of_nonneg
        (le_trans (by linarith [(abs_le.mp h1).2] : a (Y (n+1)) ≤ 1+η*M) (le_max_right _ _))
        (mul_nonneg hM.le (sub_nonneg.mpr h0))
    · have hs : ts Y (n+1) = ts Y n + η * a (Y n) * diss (Y n) := by
        unfold ts; rw [hy,sep_step]
      have h0 : 0 ≤ η*M*diss (Y n) := (abs_nonneg _).trans h2
      have hd := le_mul_of_one_le_left h0 hn.le
      rw [hs]
      linarith [(abs_le.mp h2).2]

theorem residual_lower {S : State} {M A : ℝ} (ha : 0 < a S)
    (hA : a S ≤ A) (hM : 0 < M) (hg : ∀ i : Site, |g (u S) i| ≤ M) (i : Site) :
    minWeight L eps / (1 + exp (A*M)) ≤ Mixed.residual eps S i := by
  have hf : f S (x i) ≤ A*M := by
    rw [f,Fin.sum_univ_one]
    change a S * max (g (u S) i) 0 ≤ _
    exact mul_le_mul hA (max_le ((abs_le.mp (hg i)).2) hM.le) (le_max_right _ _) (ha.le.trans hA)
  have he : label i * f S (x i) ≤ A*M := by
    unfold label
    split
    · rwa [one_mul]
    · rw [neg_one_mul]; linarith [read_nonneg ha i]
  unfold Mixed.residual
  apply le_trans (div_le_div_of_nonneg_right (weight_lb input.2.2.2.1.le i)
      (show 0 ≤ 1 + exp (A*M) by positivity))
  apply div_le_div_of_nonneg_left (weight_pos input.2.2.1 input.2.2.2.1.le i).le (by positivity)
  exact add_le_add le_rfl (Real.exp_le_exp.mpr he)

attribute [local irreducible] live

theorem bounded_read_tends_zero {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hb : BddAbove (range (ts Y))) {U : Hidden} (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hg⟩ := bounded_gates hu
  obtain ⟨D,hD⟩ := hb
  let A := max (a (Y 0)) (1+η*M) + M*(D-ts Y 0)
  have hA (n : ℕ) : a (Y n) ≤ A := by
    apply (read_control he hy ha hM hg n).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show ts Y n ≤ D from hD ⟨n,rfl⟩) _) hM.le)
  let δ := minWeight L eps / (1 + exp (A*M))
  have hδ : 0 < δ := by
    have hh := input.2.2.1
    have hh' : 0 < L := by decide
    unfold δ minWeight
    positivity
  have hd (n : ℕ) : δ ≤ diss (Y n) := by
    obtain ⟨i,hi⟩ := hl n
    refine (residual_lower (ha n) (hA n) hM (hg n) i).trans ((flux_lower (Y n) i).trans ?_)
    unfold diss
    exact single_le_sum (fun j _ => (res_pos input.2.2.1 input.2.2.2.1.le (Y n) j).le.trans
      (flux_lower (Y n) j)) hi
  have ht := tendsto_atTop_ciSup (increasing_sep he hy ha) (show BddAbove (range (ts Y)) from ⟨D,hD⟩)
  have hlim : Tendsto (fun n => (ts Y (n+1) - ts Y n)/(η*δ)) atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using (((tendsto_add_atTop_iff_nat 1).mpr ht).sub ht).div_const (η*δ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => (ha n).le)
  intro n
  apply (le_div_iff₀ (mul_pos he hδ)).mpr
  unfold ts
  rw [hy n,sep_step,add_sub_cancel_left]
  linarith [mul_le_mul_of_nonneg_left (hd n) (mul_pos he (ha n)).le]

theorem bounded_separator_fixed {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hb : BddAbove (range (ts Y))) : Fixed Y := by
  obtain ⟨U,hu⟩ := finite_hidden he hy ha hb
  exact endpoint_fixed he hy (bounded_read_tends_zero he hy ha hl hb hu) hu
    (Eventually.of_forall ha) (Eventually.of_forall hl)

end MAIS.CoinLine.Parity
