import TateRackBlocks

namespace TateRack

open Finset

noncomputable def overall (m i : ℕ) (t w : ℝ) :=
  ∑ j ∈ range (m+1), if (j:ℝ)<(m:ℝ)/2 then
    w^j * takeWeight (m-j) i t * m.choose j else 0

variable {m i : ℕ} {a t u w : ℝ}

theorem per_row (h : Scale m i a t u) (hw : 0 ≤ w) (j : ℕ) :
    a^2 * (if (j:ℝ)<(m:ℝ)/2 then remain m w (1+t^2+u) j else 0) ≤
      1024 * (if (j:ℝ)<(m:ℝ)/2 then w^j * takeWeight (m-j) i t * m.choose j else 0) := by
  split_ifs with hj
  · have hq : 2*j < m := by
      have hr : (2:ℝ)*j < m := by linarith
      exact_mod_cast hr
    have he := every_cut (q := m-j) h (by omega) (by omega)
    have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ w^j * m.choose j by positivity)
    unfold remain
    linarith only [ha]
  · simp

theorem full (h : Scale m i a t u) (hw : 0 ≤ w) (hs : 3*w ≤ 1+t^2+u) :
    a^2 * (w+(1+t^2+u))^m ≤ 2048 * overall m i t w := by
  have hm := h.size
  have hu := h.extra
  have hp := larges (show 0 < m by omega) hw (by positivity) hs
  have hh : a^2 * retained (range (m+1)) (remain m w (1+t^2+u)) Nat.cast (m/2:ℝ) ≤
      1024 * overall m i t w := by
    unfold retained overall
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun j _ => per_row h hw j
  linarith only [hh,mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

theorem realize (h : Scale m i a t u) (hw : 0 ≤ w) (hs : 3*w ≤ 1+t^2+u) :
    (∀ q, m ≤ 2*q → q ≤ m →
      Nonempty ((Σ k : Subtype (keep q t), InPos q k) ↪
               (Σ k : Subtype (keep q t), OutPos q i k))) ∧
    (∀ q, m ≤ 2*q → q ≤ m → ∀ k, keep q t k →
      Nonempty (InPos q k ↪ OutPos q i k)) ∧
    (∀ k, 2*i + 2*k = 2*(k+i)) ∧
    a^2 * (w+(1+t^2+u))^m ≤ 2048 * overall m i t w :=
  ⟨fun _ hq hb => separate_outputs (scaled_fit h hq hb),
    fun _ hq hb _ hk => allocate (uniform_capacity (scaled_fit h hq hb) hk),
    same_degree i, full h hw hs⟩

end TateRack
