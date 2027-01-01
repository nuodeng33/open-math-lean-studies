import MinorGreedy

namespace MinorSelection

def pos (b : Seq) : Seq := fun i => max (b i) 0
def neg (b : Seq) : Seq := fun i => max (-b i) 0

theorem signed (b : Seq) (n : ℕ) :
    total b n = total (pos b) n - total (neg b) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    unfold pos neg at *
    omega

theorem nonneg_sum (b : Seq) (n : ℕ) (h : ∀ i, 0 ≤ b i) :
    0 ≤ total b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (h n)

theorem quadratic_sum (b : Seq) (n : ℕ) (h : ∀ i, 0 ≤ b i) :
    total (fun i => (b i)^2) n ≤ (total b n)^2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hc := mul_nonneg (nonneg_sum b n h) (h n)
    rw [total, total]
    rw [show (total b n+b n)^2 = (total b n)^2 + (b n)^2 +
          2*(total b n * b n) by ring]
    omega

theorem both_signs (b : Seq) (n : ℕ) :
    4 * total (fun i => (b i)^2 / 4) n ≤
      total (fun i => (pos b i)^2) n + total (fun i => (neg b i)^2) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h : 4 * ((b n)^2 / 4) ≤ (pos b n)^2 + (neg b n)^2 := by
      unfold pos neg
      by_cases hb : 0 ≤ b n
      · rw [max_eq_left hb, max_eq_right (show -b n ≤ 0 by omega)]
        omega
      · rw [max_eq_right (show b n ≤ 0 by omega),
          max_eq_left (show 0 ≤ -b n by omega), neg_sq]
        omega
    simp only [total]
    omega

theorem half_square (b : Seq) (n : ℕ) (hz : total b n = 0) :
    2 * total (fun i => (b i)^2 / 4) n ≤ (total (pos b) n)^2 := by
  have he : total (neg b) n = total (pos b) n := by
    have := signed b n
    omega
  have hp := quadratic_sum (pos b) n (fun i => le_max_right _ _)
  have hn := quadratic_sum (neg b) n (fun i => le_max_right _ _)
  rw [he] at hn
  have hb := both_signs b n
  omega

theorem growth (b : Seq) (n : ℕ) (hz : total b n = 0)
    (m : ℤ) (hm : m < 26 * total (fun i => (b i)^2 / 4) n + 6) :
    m < 13 * (total (pos b) n)^2 + 6 := by
  have := half_square b n hz
  omega

theorem hilbert_degrees (L x y z w : ℤ) (hx : x < L) (hy : y < L)
    (hz : z < 4*L) (hw : w < 4*L) : x+y+z+w < 10*L-3 := by
  omega

variable {M : ℤ → Type*}

inductive Path (s : ∀ i, M i → M (i+1)) : ℕ → (t : ℤ) → M t → Prop where
  | start (t : ℤ) (x : M t) : Path s 0 t x
  | step {k : ℕ} (t : ℤ) (x : M t) :
      Path s k t x → Path s (k+1) (t+1) (s t x)

theorem backward (s : ∀ i, M i → M (i+1)) {L : ℤ}
    (hs : ∀ i, 3*L ≤ i → Function.Surjective (s i))
    (k : ℕ) (t : ℤ) (ht : 3*L + k ≤ t) (x : M t) : Path s k t x := by
  induction k generalizing t with
  | zero => exact Path.start _ _
  | succ k ih =>
    let u := t-1
    have aux (j : ℤ) (hj : 3*L+k ≤ j) (y : M (j+1)) : Path s (k+1) (j+1) y := by
      obtain ⟨z,hz⟩ := hs j (by omega) y
      rw [← hz]
      exact Path.step j z (ih j hj z)
    have h := aux u (by unfold u; omega)
    rw [show u+1=t by unfold u; omega] at h
    exact h x

theorem clearance [∀ i, Zero (M i)] (s : ∀ i, M i → M (i+1)) {L j : ℤ}
    (hs : ∀ i, 3*L ≤ i → Function.Surjective (s i)) (hL : 1 ≤ L)
    (hj : 13*L ≤ j)
    (hnil : ∀ t x, Path s (10*L-3).toNat t x → x = 0)
    (x : M j) : x = 0 := by
  exact hnil j x (backward s hs (10*L-3).toNat j (by omega) x)

end MinorSelection
