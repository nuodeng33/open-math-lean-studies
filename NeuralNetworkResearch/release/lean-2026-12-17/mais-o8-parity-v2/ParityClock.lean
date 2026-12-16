import ParityConditional
import ParityDrift

noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

def clock (η : ℝ) (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, η*|a (Y i)|
theorem tick (η : ℝ) (Y : ℕ → State) (n : ℕ) :
    clock η Y (n+1) - clock η Y n = η*|a (Y n)| := by
  rw [clock,clock,sum_range_succ,add_sub_cancel_left]

variable {η : ℝ} {Y : ℕ → State}

theorem clock_mono (he : 0 < η) (Y : ℕ → State) : Monotone (clock η Y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [tick]; positivity)

theorem speed {η : ℝ} (he : 0 < η)  (S : State) (i : Site) :
    |g (u (update L eps η S)) i - g (u S) i| ≤ 2000000 * (η*|a S|) := by
  have hs : |∑ j ∈ live L (u S), flow S j * ip (x j) (x i)| ≤ 2000000 := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ j ∈ live L (u S), Mixed.residual eps S j * 2000000)
    · apply sum_le_sum
      intro j _
      rw [abs_mul,abs_flow]
      exact mul_le_mul_of_nonneg_left (ip_cap j i)
        (res_pos input.2.2.1 input.2.2.2.1.le S j).le
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (by norm_num)
        (res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S))
  unfold g u
  rw [full_gate,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos he]
  rw [mul_comm 2000000]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg he.le (abs_nonneg (a S)))

theorem travel (he : 0 < η) (hy : motion η Y) (i : Site) {n m : ℕ} (h : n ≤ m) :
    |g (u (Y m)) i - g (u (Y n)) i| ≤ 2000000 * (clock η Y m - clock η Y n) := by
  apply dominated_increment (x:=fun k => g (u (Y k)) i) (by norm_num) _ n m h
  intro k
  dsimp only
  rw [hy k,tick]
  exact speed he (Y k) i

theorem base_travel (he : 0 < η) (hy : motion η Y) {n m : ℕ} (h : n ≤ m) :
    |grad0 (Y m) - grad0 (Y n)| ≤ 1000000 * (clock η Y m - clock η Y n) := by
  rw [grad0,grad0,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ i : Site, weight eps i * (1000000 * (clock η Y m - clock η Y n)))
  · apply sum_le_sum
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    unfold xlinear
    rw [←mul_sub,abs_mul,abs_mul,abs_label,mul_one,abs_of_pos (by positivity : 0 < weight eps i/2)]
    have hv := mul_le_mul_of_nonneg_left ((clamp_close _ _).trans (travel he hy i h)) hw.le
    linarith
  · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]

def runway := unitFee/2
def margin := runway^2/100000000
theorem runway_pos : 0 < runway := half_pos fee_pos
theorem margin_pos : 0 < margin := by unfold margin; have := runway_pos;positivity

theorem reversal_live (hy : motion η Y) (hr : Reverses Y) (n : ℕ) :
    (live L (u (Y n))).Nonempty := by
  by_contra hn
  have he : update L eps η (Y n) = Y n := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    have hK : live L (Y n 0).2 = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [update,hK,sum_empty,mul_zero,add_zero]
  have h (k : ℕ) (hk : n ≤ k) : Y k = Y n := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hy k,ih,he]
  obtain ⟨k,hk,hc⟩ := hr n
  rw [h (k+1) (hk.trans (Nat.le_succ _)),h k hk] at hc
  tauto

def Flight (S : State) :=
  runway ≤ diss S ∧ ∀ i : Site, |Mixed.residual eps S i - weight eps i/2| ≤ margin*weight eps i

private theorem live_witness {D : ℕ} {V : Hidden} (h : (live D V).Nonempty) :
    ∃ i : Datum D, 0 < g V i := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,mem_live.mp hi⟩

attribute [local irreducible] live

theorem flight_tail (hy : motion η Y) (hr : Reverses Y)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∀ᶠ n in atTop, Flight (Y n) := by
  have hh : ∀ᶠ n in atTop, ∀ i : Site,
      runway ≤ Mixed.residual eps (Y n) i ∧
      |Mixed.residual eps (Y n) i - weight eps i/2| ≤ margin*weight eps i := by
    apply eventually_all.mpr
    intro i
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    have hl : unitFee ≤ weight eps i/2 := by
      unfold unitFee weight
      split <;> norm_num [eps,L]
    have ht := residual_limit ha hu i
    have hlt : runway < weight eps i/2 := by unfold runway; linarith [fee_pos]
    have hv := (ht.sub_const (weight eps i/2)).abs
    rw [sub_self,abs_zero] at hv
    exact (ht.eventually (le_mem_nhds hlt)).and
      (hv.eventually (ge_mem_nhds (mul_pos margin_pos hw)))
  filter_upwards [hh] with n hn
  obtain ⟨i,hi⟩ := live_witness (D:=L) (V:=u (Y n)) (reversal_live hy hr n)
  exact ⟨(hn i).1.trans (diss_ge (S:=Y n) (i:=i) hi),fun j => (hn j).2⟩

end MAIS.CoinLine.Parity
