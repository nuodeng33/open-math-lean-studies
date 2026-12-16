import ParityStretch

/-! A complete late sign excursion would have a peak M that violates
    its own squared-increment budget. Both entry and exit estimates use
    the simultaneous update at the *old* state. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

variable {η s d K : ℝ} {Y : ℕ → State}

theorem excursion (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y) (k : ℕ) :
    ∃ b r : ℕ, k ≤ b ∧ b+1 ≤ r ∧ ∃ s : ℝ, (s=1 ∨ s= -1) ∧
      a (Y b) = -s * |a (Y b)| ∧ a (Y (r+1)) = -s * |a (Y (r+1))| ∧
      ∀ n, b+1 ≤ n → n ≤ r → a (Y n) = s * |a (Y n)| := by
  classical
  obtain ⟨b,hb,h1⟩ := hr k
  let r := Nat.find (hr (b+1))
  have h2 : b+1 ≤ r ∧ (0 < a (Y (r+1)) ↔ ¬ 0 < a (Y r)) := Nat.find_spec (hr (b+1))
  have h3 (n : ℕ) (h : b+1 ≤ n) (h' : n ≤ r) : 0 < a (Y n) ↔ 0 < a (Y (b+1)) := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h4 : ¬(0 < a (Y (n+1)) ↔ ¬ 0 < a (Y n)) :=
        fun hx => Nat.find_min (hr (b+1)) (show n < r from h') ⟨hn,hx⟩
      have h5 := ih (Nat.le_of_succ_le h')
      tauto
  have h4 : 0 < a (Y (r+1)) ↔ ¬0 < a (Y (b+1)) := h2.2.trans (not_congr (h3 r h2.1 le_rfl))
  refine ⟨b,r,hb,h2.1,?_⟩
  by_cases h : 0 < a (Y (b+1))
  · refine ⟨1,Or.inl rfl,?_,?_,?_⟩
    · rw [abs_of_nonpos (le_of_not_gt (h1.mp h))];ring
    · rw [abs_of_nonpos (le_of_not_gt (mt h4.mp (not_not.mpr h)))];ring
    · intro n hn hn';rw [abs_of_pos ((h3 n hn hn').mpr h),one_mul]
  · refine ⟨-1,Or.inr rfl,?_,?_,?_⟩
    · have hp : 0 < a (Y b) := by tauto
      rw [abs_of_pos hp];ring
    · rw [abs_of_pos (h4.mpr h)];ring
    · intro n hn hn';rw [abs_of_nonpos (le_of_not_gt (mt (h3 n hn hn').mp h))];ring

theorem entrance (he : 0 < η) (he' : η ≤ ηA) (hy : motion η Y) {b : ℕ}
    (hs : s=1 ∨ s= -1) (h0 : a (Y b) = -s * |a (Y b)|)
    (h1 : a (Y (b+1)) = s * |a (Y (b+1))|) (hq : curvature η (Y b) ≤ 1-η/2) :
    |a (Y (b+1))| ≤ η*(s*grad0 (Y (b+1))) := by
  have hx := secant_step η (Y b)
  have hd := grad0_increment he he' (Y b)
  rw [←hy b] at hx hd
  have hu : s*a (Y b) = -|a (Y b)| := by
    rcases hs with e|e <;> rw [e] <;> rw [e] at h0 <;> linarith
  have hv : s*a (Y (b+1)) = |a (Y (b+1))| := by
    rcases hs with e|e <;> rw [e] <;> rw [e] at h1 <;> linarith
  have hz := mul_le_mul_of_nonneg_right hq (abs_nonneg (a (Y b)))
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 he.le
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 he.le
  have hs' := congrArg (s * ·) hx
  have ht := congrArg ((1-curvature η (Y b)) * ·) hu
  rcases hs with e|e <;> subst s <;> linarith

theorem budget {A M T : ℝ} (he : 0 < η) (hd : 0 < d) (hk : 0 < K) (hm : 0 < M)
    (ha : 0 ≤ A) (h0 : A ≤ M)
    (ht : K*η^2*(3*d+2*K) < d)
    (hi : A ≤ K*η^2*M)
    (h₁ : d*T ≤ K*(η*M))
    (h₂ : η*(M^2-A^2) ≤ 2*(K*η^2*M)*(T + η*(M-A))) : False := by
  have h3 : A*A ≤ M*(K*η^2*M) := mul_le_mul h0 hi ha hm.le
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos he hd).le
  have h5 : d*(T+η*(M-A)) ≤ K*(η*M)+d*η*M := by
    linarith [mul_nonneg (mul_pos hd he).le ha]
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2*(K*η^2*M) by positivity)
  have h7 := mul_le_mul_of_nonneg_left h₂ hd.le
  have h8 := mul_lt_mul_of_pos_left ht (show 0 < η*M^2 by positivity)
  linarith only [h4,h6,h7,h8]

end MAIS.CoinLine.Parity
