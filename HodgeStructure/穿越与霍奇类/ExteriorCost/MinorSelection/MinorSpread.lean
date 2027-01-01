import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Numerical part of the filtration estimate. Geometric hypotheses are inputs. -/

namespace MinorSelection

abbrev Seq := ℕ → ℤ

def total (f : Seq) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

theorem summation (f d : Seq) (n : ℕ) :
    total (fun i => f i * d i) n =
      total f n * d n + total (fun i => total f (i+1) * (d i - d (i+1))) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    simp only [total]
    ring

theorem prefix_bound (g u d : Seq) (n : ℕ)
    (h : ∀ i, i ≤ n → total u i ≤ total g i)
    (he : total u n = total g n)
    (hd : ∀ i, i+1 < n → d (i+1) ≤ d i) :
    total (fun i => u i * d i) n ≤ total (fun i => g i * d i) n := by
  rw [summation, summation g, he]
  have aux (k : ℕ) (hk : k ≤ n) :
      total (fun i => total u (i+1) * (d i - d (i+1))) k ≤
      total (fun i => total g (i+1) * (d i - d (i+1))) k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [total]
      apply add_le_add (ih (by omega))
      by_cases hn : k+1 = n
      · rw [← hn, total, total] at he
        rw [he]
      · exact mul_le_mul_of_nonneg_right (h _ hk) (sub_nonneg.mpr (hd k (by omega)))
  have := aux n le_rfl
  omega

def spread (d : Seq) (n : ℕ) := total (fun i => d i * (d i+1)) n

theorem rounding (d g : ℤ) :
    d*(d+1) ≤ 4*(g*(g+1))-2*g-4*(g*d)+2*(d*d) := by
  have h : 0 ≤ (d-2*g)*(d-2*g-1) := by
    by_cases hp : 1 ≤ d-2*g
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [show 4*(g*(g+1))-2*g-4*(g*d)+2*(d*d) =
      d*(d+1)+(d-2*g)*(d-2*g-1) by ring]
  omega

theorem abrupt (d g : Seq) (n : ℕ) :
    spread d n ≤ 4*spread g n - 2*total g n -
      4*total (fun i => g i * d i) n + 2*total (fun i => d i * d i) n := by
  induction n with
  | zero => simp [spread, total]
  | succ n ih =>
    have hn := rounding (d n) (g n)
    unfold spread at ih ⊢
    simp only [total]
    omega

theorem pencil (g u d : Seq) (n : ℕ)
    (h : ∀ i, i ≤ n → total u i ≤ total g i)
    (he : total u n = total g n)
    (hd : ∀ i, i+1 < n → d (i+1) ≤ d i)
    (hc : -total g n ≤ 2*total (fun i => u i*d i) n -
      total (fun i => d i*d i) n) :
    spread d n ≤ 4 * spread g n := by
  have h1 := prefix_bound g u d n h he hd
  have h2 := abrupt d g n
  omega

theorem double_cover (b : ℤ) :
    (b/2)*(b/2+1) + ((b-1)/2)*((b-1)/2+1) = 2*(b^2 / 4) := by
  generalize he : b/2 = k
  rcases (show b = 2*k ∨ b = 2*k+1 by omega) with h|h
  · have h1 : (b-1)/2 = k-1 := by omega
    have h2 : b^2 = 4*(k*k) := by rw [h]; ring
    rw [h1, h2, show 4*(k*k)/4 = k*k by omega]
    ring
  · have h1 : (b-1)/2 = k := by omega
    have h2 : b^2 = 4*(k*k+k)+1 := by rw [h]; ring
    rw [h1, h2, show (4*(k*k+k)+1)/4 = k*k+k by omega]
    ring

end MinorSelection
