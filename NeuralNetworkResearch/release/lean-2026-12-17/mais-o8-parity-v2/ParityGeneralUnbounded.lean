import ParityGeneralNear
/-! # General resolution of the unbounded separator branch -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


set_option maxHeartbeats 500000 in
theorem unbounded_fixed (hp : Epsilon ε) (hL : 8 ≤ L) {η : ℝ} (hη : 0 < η)
    (hs : η ≤ stepsize L) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    Fixed L Y := by
  have hl : 0 < L := by omega
  have hh : 0 < (ceiling L:ℝ) := by exact_mod_cast (show 0 < ceiling L by have := half_width hL;omega)
  have hm : 0 < minWeight L ε := by have := hp.1;unfold minWeight; positivity
  have hab : ∀ᶠ n in atTop, w L (Y n) ≤ 0 → w L (Y (n+1)) ≤ 0 := by
    filter_upwards [
      large_coords hp hη hy ha ht (δ:=1/(8*(ceiling L:ℝ))) (by positivity),
      read_floor hp hL hη hs hy ha ht,read_ceiling hp hL hη hs hy ha ht,
      ht.eventually (eventually_ge_atTop (64*(ceiling L:ℝ)*(B L)^2/minWeight L ε))]
      with n hn hn' hnc hG hw
    let t := ts Y n
    have ht' : 0 < t := zero_lt_one.trans_le hn.1
    have hg : 16*(ceiling L:ℝ)*(B L)^2/t ≤ minWeight L ε/4 := by
      apply (div_le_iff₀ ht').mpr
      linarith only [(div_le_iff₀ hm).mp hG]
    rw [w,hy n,step_gate]
    change w L (Y n) + η*a (Y n)*vectorField L ε (Y n) (probe L) ≤ 0
    rcases le_or_gt (-t/4) (w L (Y n)) with h|h
    · have he := near_slope hp hL hn.1 rfl hg hn.2.1 h hn'
      exact add_nonpos hw (mul_nonpos_of_nonneg_of_nonpos (mul_pos hη (ha n)).le
        (he.trans (by linarith only [hm])))
    · have hx : |vectorField L ε (Y n) (probe L)| ≤ (B L)^2 :=
        (raw_control hp (Y n) (fun i => ip (x i) (probe L))
         (fun i => by rw [abs_of_nonneg (zero_le_one.trans (probe_prod i).1)]; exact (probe_prod i).2)).trans
          (mul_le_of_le_one_right (sq_nonneg _) (mass_le_one hp hl _))
      have hy := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans hx) (mul_pos hη (ha n)).le
      have hz := mul_le_mul_of_nonneg_left hnc (show 0 ≤ η*(B L)^2 by positivity)
      have hB := (absolute_caps hp hl hη hs).1
      linarith only [h,hy,hz,mul_le_mul_of_nonneg_right hB ht'.le,ht']
  have hb : ∀ᶠ n in atTop, (¬ 0 < f (Y n) (probe L)) → ¬ 0 < f (Y (n+1)) (probe L) := by
    filter_upwards [hab] with n h
    rw [probe_iff (ha n),probe_iff (ha (n+1)),not_lt,not_lt]
    exact h
  exact (sign_persistence hb).elim Or.inr (fun h => Or.inl (h.mono fun _ hi => not_not.mp hi))

#print axioms unbounded_fixed


end MAIS.CoinLine.ParityGeneral
