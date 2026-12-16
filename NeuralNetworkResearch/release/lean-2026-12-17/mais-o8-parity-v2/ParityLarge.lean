import ParityBounded

/-! Unbounded separator branch of Appendix A, L=827. The explicit tiny
    step is sufficient here (not optimized); the paper asks only for some
    positive step threshold. No dimension expansion of the training grid. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology
def ηA : ℝ := 1/10^20

theorem ηA_pos : 0 < ηA := by unfold ηA; positivity

theorem flux_upper (S : State) (i : Site) : flux S i ≤ Mixed.residual eps S i * 827 := by
  apply le_trans (le_abs_self _)
  unfold flux
  rw [abs_mul,abs_flow]
  apply mul_le_mul_of_nonneg_left _ (res_pos input.2.2.1 input.2.2.2.1.le S i).le
  have hp : (p i:ℝ) ≤ 827 := by exact_mod_cast (encoded i).1
  have hc : (c i:ℝ) ≤ 827 := by exact_mod_cast (encoded i).2.2.1
  exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (α:=ℝ) (c i))],
    by linarith [(Nat.cast_nonneg (α:=ℝ) (p i))]⟩

theorem diss_upper (S : State) : diss S ≤ 827 := by
  unfold diss
  apply le_trans (sum_le_sum (fun i _ => flux_upper S i))
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by norm_num)
    (res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S))

theorem large_coordinates {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, 1 ≤ ts Y n ∧ |(u (Y n)).1| ≤ (10001/10000) * ts Y n ∧
      |(u (Y n)).2.1| ≤ 828 * ts Y n ∧ |(u (Y n)).2.2| ≤ 829 * ts Y n := by
  let t := ts Y
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (10000*(|(u (Y 0)).1| - t 0))),
    ht.eventually (eventually_ge_atTop (|(u (Y 0)).2.1| - 827*t 0))] with n hn h0 h1
  have hx := dominated_increment (x:=fun i => (u (Y i)).1)
    zero_le_one (coord_control he hy ha) 0 n (Nat.zero_le n)
  have hp := dominated_increment (x:=fun i => (u (Y i)).2.1)
    (B:=827) (by norm_num) (price_control he hy ha) 0 n (Nat.zero_le n)
  unfold t at h0 h1
  have hxx : |(u (Y n)).1| ≤ (10001/10000) * ts Y n := by
    linarith [abs_sub_abs_le_abs_sub (u (Y n)).1 (u (Y 0)).1]
  have hpp : |(u (Y n)).2.1| ≤ 828 * ts Y n := by
    linarith [abs_sub_abs_le_abs_sub (u (Y n)).2.1 (u (Y 0)).2.1]
  refine ⟨hn,hxx,hpp,?_⟩
  have heq : (u (Y n)).2.2 = ts Y n + (u (Y n)).2.1 := by unfold ts sep; ring
  rw [heq]
  apply le_trans (abs_add_le _ _)
  rw [abs_of_pos (show 0 < ts Y n by linarith)]
  linarith

theorem large_gates {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, ∀ i : Site, |g (u (Y n)) i| ≤ 2000000 * ts Y n := by
  filter_upwards [large_coordinates he hy ha ht] with n hn
  intro i
  obtain ⟨htn,h0,h1,h2⟩ := hn
  have htn' : 0 ≤ ts Y n := by linarith
  have hp := mul_le_mul h1 (show (p i:ℝ) ≤ 827 by exact_mod_cast (encoded i).1)
    (Nat.cast_nonneg _) (by positivity)
  have hc := mul_le_mul h2 (show (c i:ℝ) ≤ 827 by exact_mod_cast (encoded i).2.2.1)
    (Nat.cast_nonneg _) (by positivity)
  simp only [g,gate,x]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  linarith

theorem read_upper {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, a (Y n) ≤ 2000002 * ts Y n := by
  have hstep : η * 2000000 ≤ 1 := by unfold ηA at he'; linarith
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((large_gates he hy ha ht).and (ht.eventually (eventually_gt_atTop 0)))
  have hA (n : ℕ) (hn : k ≤ n) : a (Y n) ≤ 2000001 * ts Y n + a (Y k) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (hk k le_rfl).2.le)
    | succ n hn ih =>
      obtain ⟨hg,htn⟩ := hk n hn
      obtain ⟨h1,h2⟩ := read_increment he (mul_pos (by norm_num : (0:ℝ) < 2000000) htn) hg
      rw [← hy n] at h1 h2
      have hmono := increasing_sep he hy ha (Nat.le_succ n)
      rcases le_or_gt (a (Y n)) (2000000 * ts Y n) with h|h
      · linarith [mul_le_mul_of_nonneg_right hstep htn.le, (abs_le.mp h1).2, ha k]
      · have hd : 0 ≤ diss (Y n) := sum_nonneg fun i _ =>
          (res_pos input.2.2.1 input.2.2.2.1.le (Y n) i).le.trans (flux_lower (Y n) i)
        have hinc : ts Y (n+1) = ts Y n + η * a (Y n) * diss (Y n) := by
          unfold ts; rw [hy,sep_step]
        have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le he.le) hd
        linarith [(abs_le.mp h2).2]
  filter_upwards [eventually_ge_atTop k,ht.eventually (eventually_ge_atTop (a (Y k)))] with n hn h
  linarith [hA n hn]

theorem small_sep_step {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, (ts Y (n+1) - ts Y n) ≤ (1/100000000) * ts Y n := by
  filter_upwards [read_upper he he' hy ha ht, ht.eventually (eventually_gt_atTop 0)] with n hn hh
  have h1 := mul_le_mul_of_nonneg_left (diss_upper (Y n)) (mul_pos he (ha n)).le
  have h2 := mul_le_mul he' hn (ha n).le (he.trans_le he').le
  have hinc : ts Y (n+1) = ts Y n + η * a (Y n) * diss (Y n) := by
    unfold ts; rw [hy,sep_step]
  unfold ηA at h2
  linarith

end MAIS.CoinLine.Parity
