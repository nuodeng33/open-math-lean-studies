module
public import Drift
@[expose] public section

/-! Drive and energy increments for any prescribed current sign.
No sign assumption at the next time is made. -/
open Real
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}

structure Regime (L : ℕ) (ε η : ℝ) : Prop extends Valid L ε η where
  four : 4 ≤ L
  cube : η * (B L)^3 ≤ 1/512

theorem b_min (v : Regime L ε η) : 9 ≤ B L := by
  have h : (4:ℝ) ≤ L := by exact_mod_cast v.four
  unfold B
  linarith

theorem bpos (L : ℕ) : 0 < B L := by unfold B;positivity

theorem Regime.tiny (v : Regime L ε η) : η * B L ≤ 1/512 := by
  exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀
    (by linarith only [b_min v] : 1 ≤ B L) (by decide : 3 ≠ 0)) v.pos.le) v.cube

def A (s : ℝ) (q : Row) := s*q.1
def T (s : ℝ) (q : Row) := tilt s q.2
def N (q : Row) := norm₂ q.2
def P (q : Row) (x : Point) := q.1 * max (gate q.2 x) 0

theorem A_sq (hs : s^2 = 1) (q : Row) : A s q ^ 2 = q.1^2 := by rw [A,mul_pow,hs,one_mul]

theorem sign_abs (hs : s^2 = 1) : |s| = 1 := by
  simpa [hs] using (Real.sqrt_sq_eq_abs s).symm

theorem read_abs (hs : s^2 = 1) (ha : 0 < A s q) : |q.1| = A s q := by
  have hh := abs_of_pos ha
  rwa [A,abs_mul,sign_abs hs,one_mul] at hh

structure Motion (L : ℕ) (η s mass : ℝ) (q r : Row) : Prop where
  nn : 0 ≤ mass
  le : mass ≤ 1
  lo : η * A s q * mass ≤ T s r - T s q
  hi : T s r - T s q ≤ η * A s q * L * mass
  bias : |r.2.1-q.2.1| ≤ T s r - T s q
  read : |A s r-A s q| ≤ η * B L * N q * mass
  hidden : norm₂ (r.2-q.2) ≤ η * B L * A s q * mass
  gain : imbalance r - imbalance q ≤ η * B L ^ 2 * A s q * (T s r - T s q)
  loss : min (imbalance q) 0 ≤ imbalance r

set_option maxHeartbeats 750000 in
theorem motion (v : Valid L ε η) (hs : s^2 = 1) (ha : 0 < A s (S j)) :
    Motion L η s (ctrl L ε S j) (S j) (update L ε η S j) := by
  have hp := v.pos
  have hb := bpos L
  have hm := ctrl_nn v S j
  have hm' := ctrl_le v S j
  have hg := force_le v S j
  have hG := n2 (force L ε S j)
  have hq := mul_nonneg hp.le ha.le
  have ⟨h1,h2⟩ := force_delta v S j
  have hd : T s (update L ε η S j) - T s (S j) =
      η * A s (S j) * delta (force L ε S j) := tilt_step _ _ _ _ _ _
  have hl := (mul_le_mul_of_nonneg_left h1 hq).trans hd.ge
  refine ⟨hm,hm',hl,?_,?_,?_,?_,?_,?_⟩
  · rw [hd, mul_assoc _ (L:ℝ)]
    exact mul_le_mul_of_nonneg_left h2 hq
  · rw [hidden_step]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,add_sub_cancel_left,abs_mul,
      abs_of_pos hp,read_abs hs ha]
    exact (mul_le_mul_of_nonneg_left (force_bias v S j) hq).trans hl
  · rw [A,A,read_step, mul_add,add_sub_cancel_left,abs_mul,sign_abs hs,one_mul,
      abs_mul,abs_of_pos hp]
    calc
      _ ≤ η * (N (S j) * (B L * ctrl L ε S j)) :=
        mul_le_mul_of_nonneg_left ((dot_le _ _).trans
          (mul_le_mul_of_nonneg_left hg (n2 _))) hp.le
      _ = _ := by ring
  · rw [hidden_step,add_sub_cancel_left,nscale,abs_mul,abs_of_pos hp,read_abs hs ha]
    exact (mul_le_mul_of_nonneg_left hg hq).trans (by ring_nf; exact le_rfl)
  · rw [radial_step,← A_sq hs]
    calc
      _ ≤ η^2 * (A s (S j)^2 * norm₂ (force L ε S j)^2) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
      _ ≤ η^2 * (A s (S j)^2 * ((B L)^2 * ctrl L ε S j)) := by
        have h := pow_le_pow_left₀ hG hg 2
        rw [mul_pow] at h
        have hc : ctrl L ε S j ^ 2 ≤ ctrl L ε S j := by nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))) (sq_nonneg _)) (sq_nonneg _)
      _ = η * B L ^ 2 * A s (S j) * (η * A s (S j) * ctrl L ε S j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · have h : (η * norm₂ (force L ε S j)) ^ 2 ≤ 1 := by
      have h' : η * norm₂ (force L ε S j) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hg.trans
          (mul_le_of_le_one_right hb.le hm')) hp.le).trans v.small.le
      nlinarith [mul_nonneg hp.le hG]
    have hh := mul_le_mul_of_nonneg_left (cauchy (S j).2 (force L ε S j)) (sq_nonneg η)
    have hi : (1 - (η * norm₂ (force L ε S j))^2) * imbalance (S j) ≤
        imbalance (update L ε η S j) := by
      apply sub_nonneg.mp
      have hi := radial_step ε η S j L
      unfold imbalance at *
      linarith only [hi,hh]
    apply le_trans _ hi
    rcases le_total 0 (imbalance (S j)) with hi | hi
    · rw [min_eq_right hi]
      exact mul_nonneg (sub_nonneg.mpr h) hi
    · rw [min_eq_left hi]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (η * norm₂ (force L ε S j))) hi]

#print axioms motion
end MAIS.CoinLine.Mixed.Geometry
