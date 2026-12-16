import ParityFixed
/-! If the separator stays bounded, all three hidden coordinates converge.
    This uses only the exact simultaneous recurrence. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology

theorem dominated_increment {x t : ℕ → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ n, |x (n+1) - x n| ≤ B * (t (n+1) - t n)) (n m : ℕ) (hm : n ≤ m) :
    |x m - x n| ≤ B * (t m - t n) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih => linarith [abs_sub_le (x (m+1)) (x m) (x n),h m]

theorem convergence_of_increment {x t : ℕ → ℝ} {B t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (hB : 0 ≤ B)
    (h : ∀ n, |x (n+1) - x n| ≤ B * (t (n+1) - t n)) :
    ∃ x₀ : ℝ, Tendsto x atTop (𝓝 x₀) := by
  let y := fun n => x n + B * t n
  have hm : Monotone y := monotone_nat_of_le_succ fun n => by
    unfold y
    linarith [(abs_le.mp (h n)).1]
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  have hb : BddAbove (range y) := by
    refine ⟨x 0 + B * (2*M-t 0),?_⟩
    rintro _ ⟨n,rfl⟩
    have htn : t n ≤ M := hM ⟨n,rfl⟩
    have hx := (abs_le.mp (dominated_increment hB h 0 n (Nat.zero_le n))).2
    unfold y
    linarith [mul_le_mul_of_nonneg_left htn hB]
  have hlim := (tendsto_atTop_ciSup hm hb).sub (ht.const_mul B)
  exact ⟨_,by simpa only [y,add_sub_cancel_right] using hlim⟩

def ts (Y : ℕ → State) := fun n => sep (u (Y n))

theorem increasing_sep {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) : Monotone (ts Y) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := coord_zero_control he.le (ha n).le
  rw [← hy n] at h
  exact sub_nonneg.mp ((abs_nonneg _).trans h)

theorem price_control {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    |(u (Y (n+1))).2.1 - (u (Y n)).2.1| ≤ 827 * (ts Y (n+1) - ts Y n) := by
  have h := abs_control he.le (ha n).le (B:=827) (by norm_num) (fun i => (p i:ℝ)) (by
    intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change (p i:ℝ) ≤ 827
    exact_mod_cast (encoded i).1)
  unfold ts
  rw [hy n]
  change |(u (Y n)).2.1 + η*a (Y n)*(∑ i ∈ live L (u (Y n)), flow (Y n) i * (p i:ℝ)) -
    (u (Y n)).2.1| ≤ _
  rw [add_sub_cancel_left]
  exact h

theorem coord_control {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    |(u (Y (n+1))).1 - (u (Y n)).1| ≤ 1 * (ts Y (n+1) - ts Y n) := by
  rw [one_mul]
  unfold ts
  rw [hy n]
  exact coord_zero_control he.le (ha n).le

theorem finite_hidden {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (hb : BddAbove (range (ts Y))) :
    ∃ U : Hidden, Tendsto (fun n => u (Y n)) atTop (𝓝 U) := by
  have ht := tendsto_atTop_ciSup (increasing_sep he hy ha) hb
  obtain ⟨x,hx⟩ := convergence_of_increment (x:=fun n => (u (Y n)).1)
    ht zero_le_one (coord_control he hy ha)
  obtain ⟨p,hp⟩ := convergence_of_increment (x:=fun n => (u (Y n)).2.1)
    ht (B:=827) (by norm_num) (price_control he hy ha)
  have hc : Tendsto (fun n => (u (Y n)).2.2) atTop (𝓝 ((⨆ n, ts Y n) + p)) := by
    simpa only [ts,sep,sub_add_cancel] using ht.add hp
  exact ⟨_,hx.prodMk_nhds (hp.prodMk_nhds hc)⟩

theorem bounded_gates {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n (i : Site), |g (u (Y n)) i| ≤ M := by
  obtain ⟨C,hC⟩ := hu.norm.bddAbove_range
  have hx (n : ℕ) : ‖u (Y n)‖ ≤ C := hC ⟨n,rfl⟩
  have hc := (norm_nonneg _).trans (hx 0)
  refine ⟨1+1655*C,by positivity,?_⟩
  intro n i
  have h := hx n
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  have h1 := mul_le_mul h.2.1 (show (p i:ℝ) ≤ 827 by exact_mod_cast (encoded i).1)
    (Nat.cast_nonneg _) hc
  have h2 := mul_le_mul h.2.2 (show (c i:ℝ) ≤ 827 by exact_mod_cast (encoded i).2.2.1)
    (Nat.cast_nonneg _) hc
  simp only [g,gate,x]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  linarith [h.1]
end MAIS.CoinLine.Parity
