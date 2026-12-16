import ParityUpdate
/-! Coordinate domination by the separator displacement, in the physical
    simultaneous update. The readout need only be nonnegative here. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def sep (r : Hidden) := r.2.2 - r.2.1
def flow (S : State) (i : Site) := Mixed.residual eps S i * label i
def flux (S : State) (i : Site) := flow S i * ((c i : ℝ) - p i)
def diss (S : State) := ∑ i ∈ live L (u S), flux S i

theorem abs_flow (S : State) (i : Site) : |flow S i| = Mixed.residual eps S i := by
  rw [flow,abs_mul,abs_of_pos (res_pos input.2.2.1 input.2.2.2.1.le S i)]
  unfold label
  split <;> simp

theorem flux_lower (S : State) (i : Site) : Mixed.residual eps S i ≤ flux S i := by
  have h := res_pos input.2.2.1 input.2.2.2.1.le S i
  unfold flux flow label
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h'|h'
  · rw [if_pos h', mul_one]
    have he : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast h'
    nlinarith
  · rw [if_neg h'.not_gt,mul_neg_one]
    have he : (c i:ℝ) + 1 ≤ p i := by exact_mod_cast h'
    nlinarith

theorem diss_pos {S : State} (hl : (live L (u S)).Nonempty) : 0 < diss S :=
  sum_pos (fun i _ => (res_pos input.2.2.1 input.2.2.2.1.le S i).trans_le (flux_lower S i)) hl

theorem sep_step (η : ℝ) (S : State) :
    sep (u (update L eps η S)) = sep (u S) + η * a S * diss S := by
  let dc := ∑ i ∈ live L (u S), flow S i * (c i:ℝ)
  let dp := ∑ i ∈ live L (u S), flow S i * (p i:ℝ)
  have hd : diss S = dc - dp := by
    unfold dc dp diss flux
    simp only [mul_sub,sum_sub_distrib]
  rw [hd]
  change ((u S).2.2 + η * a S * dc) - ((u S).2.1 + η * a S * dp) =
    (u S).2.2 - (u S).2.1 + _
  ring

theorem abs_control {S : State} {η B : ℝ} (he : 0 ≤ η) (ha : 0 ≤ a S)
    (_hB : 0 ≤ B) (f : Site → ℝ) (hf : ∀ i, |f i| ≤ B) :
    |η * a S * ∑ i ∈ live L (u S), flow S i * f i| ≤
    B * (sep (u (update L eps η S)) - sep (u S)) := by
  rw [sep_step,add_sub_cancel_left,abs_mul,abs_of_nonneg (mul_nonneg he ha),mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg he ha)
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [diss,mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_flow,mul_comm B]
  exact mul_le_mul (flux_lower S i) (hf i) (abs_nonneg _)
    ((res_pos input.2.2.1 input.2.2.2.1.le S i).le.trans (flux_lower S i))

theorem coord_zero_control {S : State} {η : ℝ} (he : 0 ≤ η) (ha : 0 ≤ a S) :
    |(u (update L eps η S)).1 - (u S).1| ≤ sep (u (update L eps η S)) - sep (u S) := by
  have h := abs_control he ha (B:=1) zero_le_one (fun _ => 1) (by simp)
  simp only [mul_one,one_mul] at h
  change |(u S).1 + η*a S*(∑ i ∈ live L (u S), flow S i) - (u S).1| ≤ _
  rw [add_sub_cancel_left]
  exact h

theorem sep_telescope {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    {n : ℕ} (ha : ∀ l ≥ n, 0 < a (Y l)) (m : ℕ) (hm : n ≤ m) :
    |(u (Y m)).1 - (u (Y n)).1| ≤ sep (u (Y m)) - sep (u (Y n)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := coord_zero_control he.le (ha m hm).le
    rw [← hy m] at h
    linarith [abs_sub_le (u (Y (m+1))).1 (u (Y m)).1 (u (Y n)).1]

theorem approaches_origin {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 0)) {n : ℕ}
    (ha : ∀ l ≥ n, 0 < a (Y l)) (hl : (live L (u (Y n))).Nonempty) :
    0 < -sep (u (Y n)) ∧ |(u (Y n)).1| ≤ -sep (u (Y n)) := by
  have ht : Tendsto (fun m => sep (u (Y m))) atTop (𝓝 (0:ℝ)) := by
    simpa only [Prod.snd_zero,Prod.fst_zero,sub_zero] using hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds
  have hh := (hu.fst_nhds.sub_const (u (Y n)).1).abs
  have hb := le_of_tendsto_of_tendsto hh (ht.sub_const (sep (u (Y n))))
    (eventually_atTop.mpr ⟨n,sep_telescope he hy ha⟩)
  have hm : sep (u (Y (n+1))) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    have h := sep_telescope he hy (n:=n+1) (fun l hl => ha l (by omega)) m hm
    exact sub_nonneg.mp ((abs_nonneg _).trans h)
  rw [hy n,sep_step] at hm
  refine ⟨by linarith [mul_pos (mul_pos he (ha n le_rfl)) (diss_pos hl)], ?_⟩
  simpa using hb

end MAIS.CoinLine.Parity
