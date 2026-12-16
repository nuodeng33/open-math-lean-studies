import ParityCross

/-! The upper curvature exclusion is deterministic. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

theorem diss_ge {S : State} {i : Site} (hl : 0 < g (u S) i) :
    Mixed.residual eps S i ≤ diss S := by
  apply (flux_lower S i).trans
  apply single_le_sum (f:=flux S)
  · intro j _
    exact (res_pos input.2.2.1 input.2.2.2.1.le S j).le.trans (flux_lower S j)
  · simpa only [live,MAIS.O8PureMask.active,mem_filter,mem_univ,true_and] using hl

theorem motion_cost {η c : ℝ} {S : State} (hc : 0 ≤ c) (hd : c ≤ diss S) :
    ((η*c)^2/2) * (a S)^2 ≤ size (u (update L eps η S)-u S) := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hd 2) (sq_nonneg (η * a S))
  have hs : (η * a S * diss S)^2 ≤ 2 * size (u (update L eps η S)-u S) := by
    rw [show η * a S * diss S = sep (u (update L eps η S)) - sep (u S) by
      rw [sep_step,add_sub_cancel_left]]
    simp only [sep,size,Prod.fst_sub,Prod.snd_sub]
    linarith [sq_nonneg ((u (update L eps η S)).1 - (u S).1),
      sq_nonneg (((u (update L eps η S)).2.2 - (u S).2.2) +
        ((u (update L eps η S)).2.1 - (u S).2.1))]
  linarith

theorem no_inc_to_zero {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (ht : Tendsto f atTop (𝓝 0)) (hi : ∀ᶠ n in atTop, f n ≤ f (n+1)) : False := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hi
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop k).and
    (ht.eventually (gt_mem_nhds (hf k)))).exists
  apply h.not_ge
  clear h
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hk n hn)

theorem curvature_upper {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, a (Y n) ≠ 0)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    limitQ η U < 2 := by
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i : Site, 0 < g U i := by
    by_contra! h'
    have hl : limitQ η U = 0 := by
      unfold limitQ
      rw [sum_eq_zero,mul_zero]
      intro j _
      simp only [max_eq_right (h' j),zero_pow (by decide : 2 ≠ 0),mul_zero]
    linarith
  let b := weight eps i / 4
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  have hb : 0 < b := by unfold b; positivity
  have hh : ∀ᶠ n in atTop, b ≤ diss (Y n) := by
    filter_upwards [(residual_limit hz hu i).eventually
      (le_mem_nhds (show b < weight eps i / 2 by unfold b; linarith)),
      (g_limit hu i).eventually (lt_mem_nhds hi)] with n h1 h2
    exact le_trans h1 (diss_ge h2)
  have hn : ∀ᶠ n in atTop, Near U (u (Y n)) := hu.eventually (near_nhds U)
  have hq := (cross_limit η hz hu).eventually (le_mem_nhds
    (show 2-(η*b)^2/4 < limitQ η U by linarith [sq_pos_of_pos (mul_pos he hb)]))
  have hd : Tendsto (fun n => distSq U (Y n)) atTop (𝓝 0) := by
    have hc : Continuous size := by unfold size; fun_prop
    simpa only [distSq,Function.comp_apply,sub_self,size,Prod.fst_zero,Prod.snd_zero,
      zero_pow (by decide : 2 ≠ 0),zero_add] using
      ((hc.tendsto _).comp (hu.sub (tendsto_const_nhds (x:=U)))).add (hz.pow 2)
  refine no_inc_to_zero (f:=fun n => distSq U (Y n)) ?_ hd ?_
  swap
  · filter_upwards [hh,hn,hq] with n hd hn hq
    rw [hy n,← sub_nonneg,energy_exact η (finite_balance he hy hz hu) hn]
    linarith [motion_cost (η:=η) hb.le hd, sq_nonneg (a (Y n)+a (update L eps η (Y n))),
      mul_le_mul_of_nonneg_right hq (sq_nonneg (a (Y n)))]
  · intro n
    exact add_pos_of_nonneg_of_pos ((sq_nonneg _).trans (size_ge _)) (sq_pos_of_ne_zero (ha n))

end MAIS.CoinLine.Parity
