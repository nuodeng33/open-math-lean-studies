import ParityPeak
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter MeasureTheory
open scoped Topology

theorem signed_step {η s : ℝ} {Y : ℕ → State} (hy : motion η Y)
    (hs : s=1 ∨ s= -1) (n : ℕ) (h : a (Y n) = s * |a (Y n)|) :
    s*a (Y (n+1)) = (1-curvature η (Y n))*|a (Y n)| + η*(s*grad0 (Y n)) := by
  have h0 : s*a (Y n) = |a (Y n)| := by
    rcases hs with e|e <;> rw [e] <;> rw [e] at h <;> linarith
  rw [hy n,secant_step,mul_add,mul_left_comm s (1-curvature η (Y n)),h0,mul_left_comm s η]

theorem low_impossible {d K η : ℝ} (hd : 0 < d) (hk : 0 < K) (hD : Drifts d K)
    (he : 0 < η) (he' : η ≤ ηA) (ht : K*η^2*(3*d+2*K) < d)
    {Y : ℕ → State} (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (htail : ∀ᶠ n in atTop, Flight (Y n) ∧ 0 ≤ curvature η (Y n) ∧
      curvature η (Y n) ≤ 1-η/2) : False := by
  obtain ⟨k,hk'⟩ := eventually_atTop.mp htail
  obtain ⟨b,r,hb,hbr,s,hs,h₀,h₁,h₂⟩ := excursion ha hr k
  let l := b+1
  have hkl : k ≤ l := hb.trans (Nat.le_succ _)
  have hl : l ≤ r := hbr
  have hA : |a (Y l)| ≤ η*(s*grad0 (Y l)) :=
    entrance he he' hy hs h₀ (h₂ l le_rfl hl) (hk' b hb).2.2
  have hB : s*grad0 (Y r) ≤ 0 := by
    have hu := signed_step hy hs r (h₂ r hl le_rfl)
    have hv : s*a (Y (r+1)) ≤ 0 := by
      rw [h₁]
      rcases hs with e|e <;> rw [e] <;> linarith [abs_nonneg (a (Y (r+1)))]
    apply nonpos_of_mul_nonpos_right _ he
    linarith [mul_nonneg (show 0 ≤ 1-curvature η (Y r) by
      linarith [(hk' r (hkl.trans hl)).2.2]) (abs_nonneg (a (Y r)))]
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc l r) (fun n => |a (Y n)|) (nonempty_Icc.mpr hl)
  obtain ⟨hlj,hjr⟩ := mem_Icc.mp hj
  let M := |a (Y j)|
  have hm : 0 < M := abs_pos.mpr (ha j)
  have hbnd (i : ℕ) (hi : l ≤ i) (hi' : i ≤ r) : |a (Y i)| ≤ M :=
    hmax i (mem_Icc.mpr ⟨hi,hi'⟩)
  have hF (i : ℕ) (hi : l ≤ i) (hi' : i ≤ r) :
      d*(clock η Y r-clock η Y i) - K*(η*M) ≤ s*grad0 (Y r)-s*grad0 (Y i) :=
    hD he hy hs hi' (fun n h h' =>
      ⟨(hk' n ((hkl.trans hi).trans h)).1,h₂ n (hi.trans h) h'.le⟩)
      hm.le (fun n h h' => hbnd n (hi.trans h) h'.le)
  have hG (i : ℕ) (hi : l ≤ i) (hi' : i ≤ r) : η*(s*grad0 (Y i)) ≤ K*η^2*M := by
    have hv := mul_nonneg hd.le (sub_nonneg.mpr (clock_mono he Y hi'))
    have hu : s*grad0 (Y i) ≤ K*(η*M) := by linarith [hF i hi hi']
    linarith [mul_le_mul_of_nonneg_left hu he.le]
  have h0 : 0 ≤ s*grad0 (Y l) :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hA) he
  apply budget (A:=|a (Y l)|) (T:=clock η Y j - clock η Y l) he hd hk hm
    (abs_nonneg _) (hbnd l le_rfl hl) ht (hA.trans (hG _ le_rfl hl))
  · linarith [hF l le_rfl hl, mul_le_mul_of_nonneg_left (clock_mono he Y hjr) hd.le]
  apply peak he hlj
  intro i hi hi'
  have ht' := signed_step hy hs i (h₂ i hi (hi'.le.trans hjr))
  have hv := h₂ (i+1) (Nat.le.step hi) (Nat.le_trans hi' hjr)
  have h1 : s*a (Y (i+1)) = |a (Y (i+1))| := by
    rcases hs with e|e <;> rw [e] <;> rw [e] at hv <;> linarith
  linarith [hG i hi (hi'.le.trans hjr),
    mul_nonneg (hk' i (hkl.trans hi)).2.1 (abs_nonneg (a (Y i)))]

theorem prelower : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η →
    ∀ {Y : ℕ → State}, motion η Y → (∀ n, a (Y n) ≠ 0) → Reverses Y →
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) →
    ∀ {U : Hidden}, Tendsto (fun n => u (Y n)) atTop (𝓝 U) → 1-rate/8 < limitQ η U := by
  obtain ⟨d,hd,K,hk,hD⟩ := data_drift
  filter_upwards [tiny_step hd hk,gt_mem_nhds admissible_positive] with η ht hη
  intro he Y hy ha hr hz U hu
  obtain ⟨he',hb⟩ := lt_min_iff.mp hη
  by_contra! hx
  have hc : limitQ η U < 1-η/2 := by linarith
  apply low_impossible hd hk hD he he'.le ht hy ha hr
  exact (flight_tail hy hr hz hu).and ((curvature_pos_tail he hz hu).and
    ((curvature_limit η hz hu).eventually (ge_mem_nhds hc)))

end MAIS.CoinLine.Parity
