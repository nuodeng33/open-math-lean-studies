import ParityCompress
import ParityWord

/-! Record the **initial** readout along with the terminal hidden vector.
    On each finite mask word this map has an inverse of Lipschitz constant
    at most 2^n on trajectories in the neighborhood. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Chamber Finset Filter
open scoped Topology

theorem zstep (η : ℝ) (S : State) (k : ℕ) : Z η (k+1) S = update L eps η (Z η k S) :=
  physical_motion η S k

def record (η : ℝ) (n : ℕ) (S : State) : State := fun _ => (a S,u (Z η n S))
def script (η : ℝ) (n : ℕ) (S : State) (j : Fin n) := live L (u (Z η j S))

def LocalCone (η : ℝ) (B : Set State) := ∀ X ∈ B, ∀ Y ∈ B,
  live L (u X) = live L (u Y) → Preserves (X-Y) (update L eps η X-update L eps η Y)

theorem inv_word {η : ℝ} {B : Set State} (hb : LocalCone η B)
    {X Y : State} (hx : ∀ n, Z η n X ∈ B) (hy : ∀ n, Z η n Y ∈ B)
    {n : ℕ} (hh : script η n X = script η n Y) :
    dist X Y ≤ (2:ℝ)^n * dist (record η n X) (record η n Y) := by
  rw [dist_eq_norm,dist_eq_norm,sup_state (X-Y),sup_state (record η n X-record η n Y)]
  change max |a (X-Y)| ‖u (X-Y)‖ ≤ (2:ℝ)^n * max |a (X-Y)| ‖u (Z η n X-Z η n Y)‖
  rcases le_total ‖u (X-Y)‖ |a (X-Y)| with h|h
  · rw [max_eq_left h]
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^n)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  rw [max_eq_right h]
  let V (k : ℕ) := Z η k X - Z η k Y
  have hi (k : ℕ) (hk : k ≤ n) :
      |a (V k)| ≤ ‖u (V k)‖ ∧ ‖u (X-Y)‖ ≤ (2:ℝ)^k * ‖u (V k)‖ := by
    induction k with
    | zero => rw [pow_zero,one_mul]; exact ⟨h,le_rfl⟩
    | succ k ih =>
      obtain ⟨h1,h2⟩ := ih (Nat.le_of_succ_le hk)
      have hm : live L (u (Z η k X)) = live L (u (Z η k Y)) :=
        congrFun hh ⟨k,hk⟩
      have hs : Preserves (V k) (V (k+1)) := by
        dsimp only [V]
        rw [zstep η X k,zstep η Y k]
        exact hb _ (hx k) _ (hy k) hm
      obtain ⟨h3,h4⟩ := hs h1
      refine ⟨h3,h2.trans ?_⟩
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  exact (hi n le_rfl).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

theorem record_bound {η : ℝ} {S : State} {R : ℝ} (hb : ∀ n, ‖Z η n S‖ ≤ R) (n : ℕ) :
    ‖record η n S‖ ≤ R := by
  rw [sup_state]
  exact max_le ((a_le (Z η 0 S)).trans (hb 0)) ((u_le (Z η n S)).trans (hb n))

def capacity := Packing.radix State Stamp

private theorem radix_at_least (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Type*) [Fintype J] [Nonempty J] : 2 ≤ Packing.radix E J := by
  unfold Packing.radix
  simpa only [mul_one] using Nat.mul_le_mul_left 2
    (show 1 ≤ Fintype.card J * 2^Module.finrank ℝ E from
      Nat.mul_pos Fintype.card_pos (by positivity))

theorem capacity_ge : 2 ≤ capacity := radix_at_least State Stamp
theorem capacity_eq : capacity = 53056 := by
  have hd : Module.finrank ℝ State = 4 := by
    simp [State,Net,Hidden,Module.finrank_pi_fintype,Module.finrank_prod]
    <;> norm_num
  rw [capacity,Packing.radix,hd]
  simp only [Stamp,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  norm_num [L]

attribute [irreducible] capacity
def rate := 1 / (capacity : ℝ)
theorem rate_pos : 0 < rate := by
  have hp : 0 < capacity := lt_of_lt_of_le (by decide) capacity_ge
  unfold rate
  positivity
theorem rate_le : rate ≤ 1/2 := by
  unfold rate
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast capacity_ge)
attribute [irreducible] rate

end MAIS.CoinLine.Parity
