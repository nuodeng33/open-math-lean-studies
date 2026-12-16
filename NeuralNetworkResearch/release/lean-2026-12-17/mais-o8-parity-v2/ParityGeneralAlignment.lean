import ParityGeneralFinite
/-! # Finite-limit displacement asymptotically lies in the balanced separator plane -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def live_limit (L : ℕ) (U : Hidden) := live L U
def plane (U V : Hidden) : ℝ := U.1*V.1+U.2.1*V.2.1+U.2.2*V.2.2
def projectionField (L : ℕ) (ε : ℝ) (U : Hidden) (S : State) := 
  ∑ i ∈ live L (u S), flow ε S i * g U i

theorem projection_update (η : ℝ) (U : Hidden) (S : State) :
    plane U (u (update L ε η S)) =
      plane U (u S)+η*a S*projectionField L ε U S := by
  let I := live L (u S)
  let M := fun i : Datum L => flow ε S i
  have hx : (∑ i ∈ I, M i * g U i) =
      U.1 * (∑ i ∈ I, M i) + U.2.1 * (∑ i ∈ I, M i * (p i:ℝ)) +
        U.2.2 * (∑ i ∈ I, M i * (c i:ℝ)) := by
    simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold g gate x
    ring
  change U.1*((u S).1+η*a S*(∑ i ∈ I, M i)) +
    U.2.1*((u S).2.1+η*a S*(∑ i ∈ I, M i*(p i:ℝ))) +
    U.2.2*((u S).2.2+η*a S*(∑ i ∈ I, M i*(c i:ℝ))) =
    plane U (u S)+η*a S*(∑ i ∈ I, M i*g U i)
  rw [hx]
  unfold plane
  ring

theorem visible {Y : ℕ → State} {U : Hidden} (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∀ᶠ n in atTop, ∀ i : Datum L, g U i ≠ 0 → (i ∈ live L (u (Y n)) ↔ i ∈ live L U) := by
  apply eventually_all.mpr
  intro i
  by_cases hz : g U i = 0
  · exact Eventually.of_forall fun _ h => (h hz).elim
  · rcases lt_or_gt_of_ne hz with h|h
    · filter_upwards [(g_limit hu i).eventually (gt_mem_nhds h)] with n hn _
      rw [mem_live,mem_live]
      exact iff_of_false hn.not_gt h.not_gt
    · filter_upwards [(g_limit hu i).eventually (lt_mem_nhds h)] with n hn _
      rw [mem_live,mem_live]
      exact iff_of_true hn h

theorem balance_on_mask {U : Hidden} (hb : balanced L ε U) :
    (∑ i ∈ live L U, weight ε i * label i * g U i) = 0 := by
  unfold balanced at hb
  unfold live MAIS.O8PureMask.active
  rw [sum_filter]
  refine (sum_congr rfl ?_).trans hb
  intro i _
  rcases lt_or_ge 0 (g U i) with h|h
  · rw [if_pos h,max_eq_left h.le]
  · rw [if_neg h.not_gt,max_eq_right h,mul_zero]

theorem projection_tends {Y : ℕ → State} {U : Hidden} (hb : balanced L ε U)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => projectionField L ε U (Y n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => ∑ i ∈ live L U, flow ε (Y n) i * g U i) atTop
      (𝓝 (∑ i ∈ live L U, weight ε i/2*label i*g U i)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((residual_limit hz hu i).mul_const _).mul_const _
  have he : (∑ i ∈ live L U, weight ε i/2*label i*g U i) = 0 := by
    have ht (i : Datum L) : weight ε i/2*label i*g U i = (1/2:ℝ)*(weight ε i*label i*g U i) := by ring
    simp only [ht,←Finset.mul_sum,balance_on_mask hb,mul_zero]
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [visible (L:=L) hu] with n hn
  unfold projectionField
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro i hi hni
    have hz : g U i = 0 := by by_contra hh; exact hni ((hn i hh).mpr hi)
    rw [hz,mul_zero]
  · intro i hi hni
    have hz : g U i = 0 := by by_contra hh; exact hni ((hn i hh).mp hi)
    rw [hz,mul_zero]
  · intro i _ _
    rfl

theorem diss_eventual_lower (hp : Epsilon ε) (hL : 0 < L) {Y : ℕ → State} {U : Hidden}
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hl : ∀ n, (live L (u (Y n))).Nonempty) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n in atTop, ω ≤ diss L ε (Y n) := by
  let ω := minWeight L ε / 4
  have hω : 0 < ω := by have := hp.1; unfold ω minWeight; positivity
  refine ⟨ω,hω,?_⟩
  have hr (i : Datum L) : ∀ᶠ n in atTop, ω ≤ residual ε (Y n) i :=
    ((residual_limit hz hu i).eventually (lt_mem_nhds (show ω < weight ε i/2 by
      unfold ω at hω ⊢;linarith only [hω,weight_lb hp.2 i]))).mono fun _ h => h.le
  filter_upwards [eventually_all.mpr hr] with n hn
  obtain ⟨i,hi⟩ := hl n
  exact ((hn i).trans (flux_lower hp (Y n) i)).trans
    (single_le_sum (fun j _ => (res_pos hp.1 hp.2 (Y n) j).le.trans (flux_lower hp (Y n) j)) hi)

theorem finite_alignment (hp : Epsilon ε) (hL : 0 < L) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) {U : Hidden}
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n in atTop, |plane U (u (Y n))-plane U U| ≤ γ*(sep U-ts Y n) := by
  obtain ⟨ω,hω,hδ⟩ := diss_eventual_lower hp hL hz hu hl
  have hb := projection_tends (finite_balance hη hy hz hu) hz hu
  have hv := (hb.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < γ*ω by rw [abs_zero];positivity)))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hv.and hδ)
  have he (n : ℕ) (hn : k ≤ n) :
      |plane U (u (Y (n+1)))-plane U (u (Y n))| ≤ γ*(ts Y (n+1)-ts Y n) := by
    rw [hy n,projection_update,add_sub_cancel_left,abs_mul,abs_of_pos (mul_pos hη (ha n))]
    unfold ts
    rw [hy n,sep_step,add_sub_cancel_left,mul_left_comm γ]
    exact mul_le_mul_of_nonneg_left
      ((hk n hn).1.le.trans (mul_le_mul_of_nonneg_left (hk n hn).2 hγ.le))
      (mul_pos hη (ha n)).le
  have hp' : Tendsto (fun m => plane U (u (Y m))) atTop (𝓝 (plane U U)) :=
    (show Continuous (plane U) by unfold plane;fun_prop).continuousAt.tendsto.comp hu
  have ht : Tendsto (ts Y) atTop (𝓝 (sep U)) :=
    hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh (m : ℕ) (hm : n ≤ m) :
      |plane U (u (Y m))-plane U (u (Y n))| ≤ γ*(ts Y m-ts Y n) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      linarith only [abs_sub_le (plane U (u (Y (m+1)))) (plane U (u (Y m))) (plane U (u (Y n))),
        he m (hn.trans hm),ih]
  have hc := le_of_tendsto_of_tendsto (hp'.sub_const (plane U (u (Y n)))).abs
    ((ht.sub_const (ts Y n)).const_mul γ) (eventually_atTop.mpr ⟨n,hh⟩)
  rwa [abs_sub_comm] at hc

#print axioms finite_alignment


end MAIS.CoinLine.ParityGeneral
