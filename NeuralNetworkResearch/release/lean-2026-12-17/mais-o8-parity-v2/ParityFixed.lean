import ParitySep

/-! The finite endpoint of Appendix A, with the original strict probe.
    The hypotheses on readout and convergence are explicit. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology
attribute [local irreducible] positive negative positives negatives live

def Fixed (Y : ℕ → State) :=
  (∀ᶠ n in atTop, 0 < f (Y n) (probe L)) ∨ (∀ᶠ n in atTop, ¬ 0 < f (Y n) (probe L))

theorem sign_persistence {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n → P (n+1)) :
    (∀ᶠ n in atTop, P n) ∨ (∀ᶠ n in atTop, ¬ P n) := by
  by_cases hh : ∀ᶠ n in atTop, ¬ P n
  · exact .inr hh
  left
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hp : ∃ n ≥ k, P n := by
    by_contra! hn
    exact hh (eventually_atTop.mpr ⟨k,hn⟩)
  obtain ⟨n,hn,hpn⟩ := hp
  apply eventually_atTop.mpr
  refine ⟨n,fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact hpn
  | succ m hm ih => exact hk m (hn.trans hm) ih

theorem probe_iff {S : State} (h : 0 < a S) :
    0 < f S (probe L) ↔ 0 < w S := by
  rw [f,Fin.sum_univ_one]
  change 0 < a S * max (w S) 0 ↔ _
  rw [mul_pos_iff_of_pos_left h]
  simp

theorem from_one_way {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ᶠ n in atTop, 0 < a (Y n))
    (hm : (∀ᶠ n in atTop, 0 ≤ slope (Y n)) ∨
          (∀ᶠ n in atTop, w (Y n) ≤ 0 → slope (Y n) ≤ 0)) :
    Fixed Y := by
  rcases hm with hm|hm
  · apply sign_persistence
    filter_upwards [ha,hm,(eventually_atTop.2 (by
      obtain ⟨k,hk⟩ := eventually_atTop.mp ha
      exact ⟨k,fun n hn => hk (n+1) (by omega)⟩) : ∀ᶠ n in atTop, 0 < a (Y (n+1)))]
      with n hn hs hn'
    rw [probe_iff hn,probe_iff hn']
    intro h
    unfold w at h ⊢
    rw [hy,slope_update]
    exact add_pos_of_pos_of_nonneg h (mul_nonneg (mul_pos he hn).le hs)
  · have hp : ∀ᶠ n in atTop, (¬ 0 < f (Y n) (probe L)) → ¬ 0 < f (Y (n+1)) (probe L) := by
      have ht : ∀ᶠ n in atTop, 0 < a (Y (n+1)) := by
        obtain ⟨k,hk⟩ := eventually_atTop.mp ha
        exact eventually_atTop.mpr ⟨k,fun n hn => hk (n+1) (by omega)⟩
      filter_upwards [ha,hm,ht] with n hn hs hn'
      rw [probe_iff hn,probe_iff hn',not_lt,not_lt]
      intro h
      unfold w at h ⊢
      rw [hy,slope_update]
      exact add_nonpos h (mul_nonpos_of_nonneg_of_nonpos (mul_pos he hn).le (hs h))
    rcases sign_persistence hp with h|h
    · exact .inr h
    exact .inl (h.mono fun _ hh => not_not.mp hh)

theorem endpoint_fixed {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    {U : Hidden} (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hpos : ∀ᶠ n in atTop, 0 < a (Y n))
    (hl : ∀ᶠ n in atTop, (live L (u (Y n))).Nonempty) : Fixed Y := by
  have hw : Tendsto (fun n => w (Y n)) atTop (𝓝 (gate U (probe L))) :=
    (show Continuous (fun r => gate r (probe L)) by unfold gate; fun_prop).continuousAt.tendsto.comp hu
  rcases lt_trichotomy (gate U (probe L)) 0 with h|h|h
  · right
    filter_upwards [hpos,hw.eventually (gt_mem_nhds h)] with n hn hh
    rw [probe_iff hn]; exact hh.not_gt
  swap
  · left
    filter_upwards [hpos,hw.eventually (lt_mem_nhds h)] with n hn hh
    exact (probe_iff hn).mpr hh
  apply from_one_way he hy hpos
  by_cases ht : ∃ i : Site, g U i = 0
  swap
  · push_neg at ht
    exact (constant_mask_sign ha hu hpos ht).imp_right (fun h => h.mono (fun _ h _ => h))
  rcases tied_classification h ht (finite_balance he hy ha hu) with h0|hN|hP|hd
  · subst U
    right
    obtain ⟨k,hk⟩ := eventually_atTop.mp hpos
    filter_upwards [eventually_ge_atTop k,hl] with n hn hl' hw'
    obtain ⟨hd,hu'⟩ := approaches_origin he hy hu (fun l h => hk l (hn.trans h)) hl'
    rw [sep,neg_sub] at hd hu'
    exact (origin_slope (hk n hn) hl' hd hu' hw').le
  · right
    have hh : ∀ᶠ n in atTop, OnlyNegative (u (Y n)) := by
      apply eventually_all.mpr
      intro i
      by_cases h : p i < c i
      · exact ((g_limit hu i).eventually (gt_mem_nhds (hN i h))).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [hh] with n hn _
    have heq : positives (u (Y n)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hg,hp⟩ := (memP (i:=i) (u:=u (Y n))).mp hi
      exact hg.asymm (hn i hp)
    unfold slope
    rw [heq,sum_empty,zero_sub,neg_nonpos]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (res_pos input.2.2.1 input.2.2.2.1.le _ _).le (by positivity)
  · left
    have hh : ∀ᶠ n in atTop, OnlyPositive (u (Y n)) := by
      apply eventually_all.mpr
      intro i
      by_cases h : c i < p i
      · exact ((g_limit hu i).eventually (gt_mem_nhds (hP i h))).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [hh] with n hn
    have heq : negatives (u (Y n)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hg,hp⟩ := (memN (i:=i) (u:=u (Y n))).mp hi
      exact hg.asymm (hn i hp)
    unfold slope
    rw [heq,sum_empty,sub_zero]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (res_pos input.2.2.1 input.2.2.2.1.le _ _).le (by positivity)
  right
  obtain ⟨hp,hc,hz,i,hi⟩ := hd
  obtain ⟨hgi,hic⟩ := (memN (i:=i) (u:=U)).mp hi
  have hw' := (hu.fst_nhds.add (hu.snd_nhds.snd_nhds.const_mul 414)).eventually (gt_mem_nhds hz)
  have hc' := (hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds).eventually (gt_mem_nhds (sub_neg.mpr hc))
  filter_upwards [hw',hc',hu.snd_nhds.fst_nhds.eventually (gt_mem_nhds hp),hpos,
    (g_limit hu i).eventually (lt_mem_nhds hgi)] with n hn hn' hp' ha' hi' _
  exact (downward_slope ha' hp' (sub_neg.mp hn') hn
    ⟨i,(memN (i:=i) (u:=u (Y n))).mpr ⟨hi',hic⟩⟩).le

end MAIS.CoinLine.Parity
