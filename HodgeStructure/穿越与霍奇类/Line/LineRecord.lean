import LineFree

noncomputable section
namespace LineCost

theorem occupied {k : ℕ} (hk : 3 ≤ k) (M : Matrix (Fin k) (Fin k) ℝ)
    (h : M.PosDef) (hd : ∀ i, M i i ≤ 5) {d r t : ℝ} (ht : |t| ≤ d)
    (hr : ((k+3).factorial : ℝ) * |r| = 6*|M.det| * |t|) :
    5*|r| ≤ 6*d := by
  have hm := bound M h hd
  rw [Fintype.card_fin] at hm
  have hf := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 5)).trans (ratioReal k hk)
  have hp : (0:ℝ) < (k+3).factorial := by exact_mod_cast Nat.factorial_pos _
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_left_comm,hr]
  have hn := mul_le_mul hf ht (abs_nonneg t) hp.le
  linarith

/-- Intersection data after choosing a component and one allowed expansion.
The last two columns can require a simultaneous change of basis. -/
inductive Record : ℕ → ℝ → ℝ → Prop where
  | zero (k : ℕ) (d : ℝ) (hd : 0 ≤ d) : Record k d 0
  | add {k : ℕ} {d e r t : ℝ} (a : Record k d r) (b : Record k e t) :
      Record k (d+e) (r+t)
  | both {d r s t : ℝ} (hs : |s| = 1) (ht : |t| ≤ d)
      (hr : 20 * |r| = |5*5 - s*s| * |t|) : Record 2 d r
  | one {d r s : ℝ} (hs : |s| = 1) {p q x y u v e : Fin 5 → ℝ}
      (he : ∀ i, |e i| = 1) (hp : ∀ i, One (p i) s (x i) (y i))
      (hq : ∀ i, One (q i) s (u i) (v i)) (hd : ∀ i, p i + q i = d)
      (hr : 25*r = ∑ i, e i * ((5*x i-s*y i) - (5*u i-s*v i))) : Record 2 d r
  | block {k : ℕ} (hk : 3 ≤ k) (M : Matrix (Fin k) (Fin k) ℝ)
      (h : M.PosDef) (hd : ∀ i, M i i ≤ 5) {d r t : ℝ} (ht : |t| ≤ d)
      (hr : ((k+3).factorial : ℝ) * |r| = 6*|M.det| * |t|) : Record k d r
  | cut {k : ℕ} {d r : ℝ} {p q x y e : Fin (k+4) → ℝ}
      (he : ∀ i, |e i| = 1) (hp : ∀ i, Record k (p i) (x i))
      (hq : ∀ i, Record k (q i) (y i)) (hd : ∀ i, p i + q i = d)
      (hr : ((k+4:ℕ):ℝ) * r = ∑ i, e i * (x i - y i)) : Record (k+1) d r

theorem estimate {k : ℕ} {d r : ℝ} (a : Record k d r) : 5*|r| ≤ 6*d := by
  induction a with
  | zero _ _ hd =>
    rw [abs_zero]
    linarith
  | @add _ _ _ r t _ _ ia ib => linarith [abs_add_le r t]
  | both hs ht hr => exact pairFull hs ht hr
  | one hs he hp hq hd hr => exact pairFree hs he hp hq hd hr
  | block hk M h hd ht hr => exact occupied hk M h hd ht hr
  | cut he _ _ hd hr ia ib => exact freeLift he ia ib hd hr

end LineCost
