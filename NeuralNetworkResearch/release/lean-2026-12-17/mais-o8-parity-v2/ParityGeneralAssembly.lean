import ParityGeneralShape
import ParityGeneralUnbounded
/-! # From physical motion to Appendix A.2
The remaining mathematical obligation is explicit: the finite nonzero limit
with both strict signs and a positive probe projection in the limit mask.
-/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}

open MeasureTheory

def Completes (L : ℕ) (ε : ℝ) : Prop :=
  ∀ {η : ℝ}, 0 < η → ∀ {Y : ℕ→State}, motion L ε η Y →
    ∀ {U : Hidden} {l : ℝ}, widthShape L U l → U.2.1 ≠ 0 → -1/2 < l →
    (∀ n, 0 < a (Y n)) → (∀ n, (live L (u (Y n))).Nonempty) →
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) →
    Tendsto (fun n => u (Y n)) atTop (𝓝 U) →
    balanced L ε U → (live L U).Nonempty →
    0 < maskField L ε (live L U) (probe L) → Fixed L Y

def Oriented (L : ℕ) (ε : ℝ) : Prop :=
  ∀ {U : Hidden} {l : ℝ}, widthShape L U l → U.2.1 < 0 → balanced L ε U → 1 < l

theorem finite_fixed (hp : Epsilon ε) (hL : 8 ≤ L) (hc : Completes L ε)
    (ho : Oriented L ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (hy : motion L ε η Y) (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    {U : Hidden} (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) : Fixed L Y := by
  have hw : Tendsto (fun n => w L (Y n)) atTop (𝓝 (gate U (probe L))) :=
    (show Continuous (fun r => gate r (probe L)) by unfold gate;fun_prop).continuousAt.tendsto.comp hu
  rcases lt_trichotomy (gate U (probe L)) 0 with h|h|h
  · right
    filter_upwards [hw.eventually (gt_mem_nhds h)] with n hn
    rw [probe_iff (ha n)]
    exact hn.not_gt
  swap
  · left
    filter_upwards [hw.eventually (lt_mem_nhds h)] with n hn
    exact (probe_iff (ha n)).mpr hn
  by_cases hh : U = 0
  · apply one_way he hy ha
    right
    subst U
    filter_upwards with n hw'
    exact (origin_slope hL hp (ha n) (hl n)
      (approaches_origin hp he hy hu (fun l _ => ha l) (hl n)).1
      (approaches_origin hp he hy hu (fun l _ => ha l) (hl n)).2 hw').le
  have hb := finite_balance he hy hz hu
  by_cases ht : ∃ i : Datum L, g U i = 0
  swap
  · push_neg at ht
    have hh : ∀ᶠ n in atTop, live L (u (Y n)) = live L U := by
      filter_upwards [visible (L:=L) hu] with n hn
      exact Finset.ext fun i => hn i (ht i)
    obtain ⟨k,hk⟩ := hh.exists
    exact fixed_mask hp he hy (hk ▸ hl k) ha hz hu hh
  obtain ⟨l,hb',h₀,h₁⟩ := represent_limit h ht hh
  have hs : widthShape L U l := ⟨h₀,h₁⟩
  by_cases hJ : (live L U).Nonempty
  swap
  · obtain ⟨i,hi⟩ := all_off_unique_tie hL hs hb' hJ
    have hh (j : Datum L) : ∀ᶠ n in atTop, j ≠ i → j ∉ live L (u (Y n)) := by
      by_cases h : j=i
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · filter_upwards [(g_limit hu j).eventually (gt_mem_nhds (hi j h))] with n hn _
        exact mt mem_live.mp hn.not_gt
    apply fixed_mask hp he hy (singleton_nonempty i) ha hz hu
    filter_upwards [eventually_all.mpr hh] with n hn
    have hm : live L (u (Y n)) ⊆ {i} := by
      intro j hj
      exact mem_singleton.mpr (by_contra fun he => hn j he hj)
    obtain ⟨j,hj⟩ := hl n
    have heq := mem_singleton.mp (hm hj)
    exact subset_antisymm hm (singleton_subset_iff.mpr (heq ▸ hj))
  have hm : -1/2 < l := by
    rcases lt_or_gt_of_ne hb' with hx|hx
    · linarith only [ho hs hx hb]
    · exact lambda_pos_price hL hs hx (present_signs hp hb hJ).1
  by_cases hq : 0 < maskField L ε (live L U) (probe L)
  · exact hc he hy hs hb' hm ha hl hz hu hb hJ hq
  apply one_way he hy ha
  right
  filter_upwards [late_ties_off hL hp he hy hm h₀ h₁ hb' ha hl hz hu] with n hn hw
  have hh := (probe_slope hp (ha n) (hl n)).le
  rw [hn hw] at hh
  exact hh.trans (not_lt.mp hq)

theorem freezes {η : ℝ} {Y : ℕ → State} (hy : motion L ε η Y)
    {n : ℕ} (hn : ¬(live L (u (Y n))).Nonempty) : Fixed L Y := by
  have he : update L ε η (Y n) = Y n := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    have hK : live L (Y n 0).2 = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [update,hK,sum_empty,mul_zero,add_zero]
  have h : ∀ᶠ k in atTop, Y k = Y n := by
    apply eventually_atTop.mpr
    refine ⟨n,fun k hk => ?_⟩
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hy k,ih,he]
  by_cases hp : 0 < f (Y n) (probe L)
  · exact .inl (h.mono fun k hk => hk.symm ▸ hp)
  · exact .inr (h.mono fun k hk => hk.symm ▸ hp)

theorem positive_fixed (hp : Epsilon ε) (hL : 8 ≤ L) (hW : Completes L ε) (ho : Oriented L ε) {η : ℝ} (he : 0 < η) (he' : η ≤ stepsize L)
    {Y : ℕ → State} (hy : motion L ε η Y) (ha : ∀ n, 0 < a (Y n)) : Fixed L Y := by
  by_cases ha' : ∀ n, (live L (u (Y n))).Nonempty
  swap
  · obtain ⟨n,hn⟩ := not_forall.mp ha'
    exact freezes hy hn
  by_cases hb : BddAbove (range (ts Y))
  · obtain ⟨U,hu⟩ := finite_hidden hp he hy ha hb
    exact finite_fixed hp hL hW ho he hy ha ha' (bounded_read_tends_zero hp (by omega) he hy ha ha' hb hu) hu
  apply unbounded_fixed hp hL he he' hy ha
  apply tendsto_atTop.2
  intro d
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_bddAbove_iff.mp hb d
  exact eventually_atTop.mpr ⟨k,fun n hn => hk.le.trans (increasing_sep hp he hy ha hn)⟩

def fixedStrict (Y : ℕ → State) :=
  (∀ᶠ n in atTop, 0 < a (Y n)) ∨ (∀ᶠ n in atTop, a (Y n) < 0)

theorem fixed_sign_fixed (hp : Epsilon ε) (hL : 8 ≤ L) (hW : Completes L ε) (ho : Oriented L ε) {η : ℝ} (he : 0 < η) (he' : η ≤ stepsize L)
    {Y : ℕ → State} (hy : motion L ε η Y) (ha : fixedStrict Y) : Fixed L Y := by
  rcases ha with ha|ha
  · obtain ⟨k,hk⟩ := eventually_atTop.mp ha
    let V : ℕ → State := fun n => Y (k+n)
    have hv : motion L ε η V := by
      intro n
      simp only [V,← Nat.add_assoc, hy (k+n)]
    have ht (P : State → Prop) (h : ∀ᶠ n in atTop, P (V n)) : ∀ᶠ n in atTop, P (Y n) := by
      obtain ⟨m,hm⟩ := eventually_atTop.mp h
      apply eventually_atTop.mpr
      refine ⟨k+m,fun n hn => ?_⟩
      have h' := hm (n-k) (by omega)
      simp only [V,Nat.add_sub_of_le (show k ≤ n by omega)] at h'
      exact h'
    exact (positive_fixed hp hL hW ho he he' hv (fun n => hk _ (Nat.le_add_right k n))).imp
      (ht (fun S => 0 < f S (probe L))) (ht (fun S => ¬0 < f S (probe L)))
  · right
    filter_upwards [ha] with n hn
    rw [not_lt,f,Fin.sum_univ_one]
    exact mul_nonpos_of_nonpos_of_nonneg hn.le (le_max_right _ _)


def Z (L : ℕ) (ε η : ℝ) (n : ℕ) (S : State) := evolve L ε η S n
def hit (L : ℕ) (ε η : ℝ) (n : ℕ) : Set State := {S | 0 < f (Z L ε η n S) (probe L)}
def strictEvent (L : ℕ) (ε η : ℝ) : Set State := {S | fixedStrict (fun n => Z L ε η n S)}
def lastingHit (L : ℕ) (ε η : ℝ) : Set State := {S | ∀ᶠ n in atTop, S ∈ hit L ε η n}
def phase (L : ℕ) (ε η : ℝ) (δ : ℕ) : Set State := {S | ∀ᶠ n in atTop, S ∈ hit L ε η (2*n+δ)}

theorem measurable_hit (η : ℝ) (n : ℕ) : MeasurableSet (hit L ε η n) :=
  measurableSet_lt measurable_const ((measurable_f 1 (probe L)).comp (evolve_m 1 L ε η n))

theorem strict_measurable (η : ℝ) : MeasurableSet (strictEvent L ε η) := by
  have hm (n : ℕ) : Measurable (fun S => a (Z L ε η n S)) :=
    ((measurable_pi_apply (0 : Fin 1)).comp (evolve_m 1 L ε η n)).fst
  exact (Parity.measurable_eventual (A:=fun n => {S | 0 < a (Z L ε η n S)})
    (fun n => measurableSet_lt measurable_const (hm n))).union
    (Parity.measurable_eventual (A:=fun n => {S | a (Z L ε η n S) < 0})
    (fun n => measurableSet_lt (hm n) measurable_const))

theorem physical_motion (η : ℝ) (S : State) : motion L ε η (fun n => Z L ε η n S) := fun _ => rfl

theorem strict_fixed (hp : Epsilon ε) (hL : 8 ≤ L) (hw : Completes L ε) (ho : Oriented L ε) {η : ℝ} (he : 0 < η) (he' : η ≤ stepsize L) {S : State}
    (hS : S ∈ strictEvent L ε η) : (∀ᶠ n in atTop, S ∈ hit L ε η n) ∨
                                (∀ᶠ n in atTop, S ∉ hit L ε η n) :=
  fixed_sign_fixed hp hL hw ho he he' (physical_motion (L:=L) (ε:=ε) η S) hS

theorem strict_phase_identical (hp : Epsilon ε) (hL : 8 ≤ L) (hw : Completes L ε) (ho : Oriented L ε) {η : ℝ} (he : 0 < η) (he' : η ≤ stepsize L) (δ : ℕ) :
    strictEvent L ε η ∩ phase L ε η δ = strictEvent L ε η ∩ lastingHit L ε η := by
  ext S
  apply and_congr_right
  intro hS
  have ht : Tendsto (fun n : ℕ => 2*n + δ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun n hn => by omega⟩
  refine ⟨fun h => ?_,fun h => ht.eventually h⟩
  rcases strict_fixed hp hL hw ho he he' hS with ha|hb
  · exact ha
  · obtain ⟨_,hn,hny⟩ := ((ht.eventually hb).and h).exists
    exact (hn hny).elim

theorem appendix_A2 (hp : Epsilon ε) (hL : 8 ≤ L) (hw : Completes L ε) (ho : Oriented L ε) {η : ℝ} (he : 0 < η) (he' : η ≤ stepsize L)
    (μ : Measure State) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (strictEvent L ε η ∩ hit L ε η n)) atTop
      (𝓝 (μ.real (strictEvent L ε η ∩ lastingHit L ε η))) := by
  apply Parity.measure_limit _ (fun n => (strict_measurable (L:=L) (ε:=ε) η).inter (measurable_hit (L:=L) (ε:=ε) η n))
    ((strict_measurable (L:=L) (ε:=ε) η).inter (Parity.measurable_eventual (measurable_hit (L:=L) (ε:=ε) η)))
  apply Eventually.of_forall
  intro S
  by_cases hS : S ∈ strictEvent L ε η
  · rcases strict_fixed hp hL hw ho he he' hS with h|h
    · exact h.mono fun n hn => iff_of_true ⟨hS,hn⟩ ⟨hS,h⟩
    · have hn : S ∉ lastingHit L ε η := by
        intro hp
        obtain ⟨_,a',b'⟩ := (h.and hp).exists
        exact a' b'
      exact h.mono fun n hny => iff_of_false (fun h => hny h.2) (fun h => hn h.2)
  exact Eventually.of_forall fun n => iff_of_false (fun h => hS h.1) (fun h => hS h.1)



end MAIS.CoinLine.ParityGeneral
