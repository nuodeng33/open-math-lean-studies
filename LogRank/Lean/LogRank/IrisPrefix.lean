module

public import LogRank.IrisAxes

/-! Use one increment for each possible arrival time of the last occupied slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {d n : ℕ} {c : ℝ} {x y : J → ℝ} {D : Matrix I J ℝ}

theorem score_prefix (D : Matrix I J ℝ) (p : Mica.Packet I) (d : ℕ) (ε : ℝ)
    (hc : 1 ≤ c) (t : J → ℕ) (w : ℕ → J → ℝ) (b : ℕ → ℝ)
    (ht : ∀ j, t j < n) (hx : ∀ j, 0 ≤ x j)
    (hw : ∀ i < n, ∀ j, t j ≤ i → x j ≤ c*(w i j)^2)
    (hb : ∀ j, x j ≤ b (t j)*(c*(w (t j) j)^2))
    (hp : ∀ i < n, 0 ≤ b i) :
    Mica.score d ε p (axes D x) ≤
      ε + ∑ i ∈ range n, (d*b i)*(c^d*Mica.score d 0 p (cov D (w i))) := by
  let y (m : ℕ) (j : J) := if t j < m then x j else 0
  have he : y n = x := by funext j; exact ite_eq_left (ht j)
  rw [← he]
  suffices hh : Track n c (fun i => axes D (y i)) (fun i => cov D (w i)) b from
    hh.bound hc p d ε
  refine track_axes D y w b ?_ ?_ ?_ ?_ ?_ hp
  · intro j
    simp [y]
  · intro i _ j
    unfold y
    split
    · exact hx _
    exact le_rfl
  · intro i _ j
    unfold y
    split
    · next h => rw [ite_eq_left (by omega)]
    split
    · exact hx _
    exact le_rfl
  · intro i hi j
    unfold y
    split
    · next h => exact hw i hi j (by omega)
    exact mul_nonneg (zero_le_one.trans hc) (sq_nonneg _)
  intro i hi j
  have hn := mul_nonneg (hp _ hi) (mul_nonneg (zero_le_one.trans hc) (sq_nonneg (w i j)))
  rcases lt_trichotomy (t j) i with h | h | h
  · simpa only [y,ite_eq_left h,ite_eq_left (show t j < i+1 by omega),sub_self] using hn
  · subst i
    simpa [y] using hb j
  · simpa only [y,ite_eq_right h.not_gt,ite_eq_right (show ¬ t j < i+1 by omega),sub_self] using hn

end LogRank.Iris
