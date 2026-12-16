import ParityEvent
/-! # General physical model and coordinate control
Generic parts of the fixed-parameter proof (notably the dominating-increment
and convergence lemmas) are reused directly. All physical steps below use Mixed.update. -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def Epsilon (ε : ℝ) := 0 < ε ∧ ε ≤ 1
def largeWeight (L : ℕ) (ε : ℝ) := 1+(L:ℝ)*(1-ε)/ε
def ceiling (L : ℕ) := (L+1)/2
def stepsize (L : ℕ) := 1/(512*B L^3)
def w (L : ℕ) (S : State) := gate (u S) (probe L)
def motion (L : ℕ) (ε η : ℝ) (Y : ℕ → State) := ∀ n, Y (n+1) = update L ε η (Y n)
def ts (Y : ℕ → State) := fun n => sep (u (Y n))
abbrev Fixed (L : ℕ) (Y : ℕ → State) :=
  (∀ᶠ n in atTop, 0 < f (Y n) (probe L)) ∨ (∀ᶠ n in atTop, ¬ 0 < f (Y n) (probe L))
@[simp] theorem probe_pair (L : ℕ) : probe L = ((ceiling L : ℝ),0) := rfl

def flow ε (S : State) (i : Datum L) := Mixed.residual ε S i * label i
def flux ε (S : State) (i : Datum L) := flow ε S i * ((c i : ℝ) - p i)
def diss L ε (S : State) := ∑ i ∈ live L (u S), flux ε S i

theorem abs_flow (hp : Epsilon ε) (S : State) (i : Datum L) : |flow ε S i| = Mixed.residual ε S i := by
  rw [flow,abs_mul,abs_of_pos (res_pos hp.1 hp.2 S i)]
  unfold label
  split <;> simp

theorem flux_lower (hp : Epsilon ε) (S : State) (i : Datum L) : Mixed.residual ε S i ≤ flux ε S i := by
  have h := res_pos hp.1 hp.2 S i
  unfold flux flow label
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h'|h'
  · rw [if_pos h', mul_one]
    have he : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast h'
    nlinarith
  · rw [if_neg h'.not_gt,mul_neg_one]
    have he : (c i:ℝ) + 1 ≤ p i := by exact_mod_cast h'
    nlinarith

theorem diss_pos (hp : Epsilon ε) {S : State} (hl : (live L (u S)).Nonempty) : 0 < diss L ε S :=
  sum_pos (fun i _ => (res_pos hp.1 hp.2 S i).trans_le (flux_lower hp S i)) hl

theorem sep_step (η : ℝ) (S : State) :
    sep (u (update L ε η S)) = sep (u S) + η * a S * diss L ε S := by
  let dc := ∑ i ∈ live L (u S), flow ε S i * (c i:ℝ)
  let dp := ∑ i ∈ live L (u S), flow ε S i * (p i:ℝ)
  have hd : diss L ε S = dc - dp := by
    unfold dc dp diss flux
    simp only [mul_sub,sum_sub_distrib]
  rw [hd]
  change ((u S).2.2 + η * a S * dc) - ((u S).2.1 + η * a S * dp) =
    (u S).2.2 - (u S).2.1 + _
  ring

theorem abs_control (hp : Epsilon ε) {S : State} {η B : ℝ} (he : 0 ≤ η) (ha : 0 ≤ a S)
    (_hB : 0 ≤ B) (f : Datum L → ℝ) (hf : ∀ i, |f i| ≤ B) :
    |η * a S * ∑ i ∈ live L (u S), flow ε S i * f i| ≤
    B * (sep (u (update L ε η S)) - sep (u S)) := by
  rw [sep_step,add_sub_cancel_left,abs_mul,abs_of_nonneg (mul_nonneg he ha),mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg he ha)
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [diss,mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_flow hp,mul_comm B]
  exact mul_le_mul (flux_lower hp S i) (hf i) (abs_nonneg _)
    ((res_pos hp.1 hp.2 S i).le.trans (flux_lower hp S i))

theorem coord_zero_control (hp : Epsilon ε) {S : State} {η : ℝ} (he : 0 ≤ η) (ha : 0 ≤ a S) :
    |(u (update L ε η S)).1 - (u S).1| ≤ sep (u (update L ε η S)) - sep (u S) := by
  have h := abs_control (L:=L) hp he ha (B:=1) zero_le_one (fun _ => 1) (by simp)
  simp only [mul_one,one_mul] at h
  change |(u S).1 + η*a S*(∑ i ∈ live L (u S), flow ε S i) - (u S).1| ≤ _
  rw [add_sub_cancel_left]
  exact h

theorem sep_telescope (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    {n : ℕ} (ha : ∀ l ≥ n, 0 < a (Y l)) (m : ℕ) (hm : n ≤ m) :
    |(u (Y m)).1 - (u (Y n)).1| ≤ sep (u (Y m)) - sep (u (Y n)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := coord_zero_control (L:=L) hp he.le (ha m hm).le
    rw [← hy m] at h
    linarith [abs_sub_le (u (Y (m+1))).1 (u (Y m)).1 (u (Y n)).1]

theorem approaches_origin (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 0)) {n : ℕ}
    (ha : ∀ l ≥ n, 0 < a (Y l)) (hl : (live L (u (Y n))).Nonempty) :
    0 < -sep (u (Y n)) ∧ |(u (Y n)).1| ≤ -sep (u (Y n)) := by
  have ht : Tendsto (fun m => sep (u (Y m))) atTop (𝓝 (0:ℝ)) := by
    simpa only [Prod.snd_zero,Prod.fst_zero,sub_zero] using hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds
  have hh := (hu.fst_nhds.sub_const (u (Y n)).1).abs
  have hb := le_of_tendsto_of_tendsto hh (ht.sub_const (sep (u (Y n))))
    (eventually_atTop.mpr ⟨n,sep_telescope hp he hy ha⟩)
  have hm : sep (u (Y (n+1))) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    have h := sep_telescope hp he hy (n:=n+1) (fun l hl => ha l (by omega)) m hm
    exact sub_nonneg.mp ((abs_nonneg _).trans h)
  rw [hy n,sep_step] at hm
  refine ⟨by linarith [mul_pos (mul_pos he (ha n le_rfl)) (diss_pos (L:=L) hp hl)], ?_⟩
  simpa using hb


#print axioms approaches_origin


end MAIS.CoinLine.ParityGeneral
