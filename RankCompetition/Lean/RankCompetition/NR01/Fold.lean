module

public import RankCompetition.NR01.Model

/-! A discrete reflection. Row and column indices can repeat after a
fold. Opposite parities and the new interval width suffice for the
next step. No trigonometric approximations enter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01

def fold (c x : ℕ) := x - c + (c - x)

theorem fold_bound {c x : ℕ} (h : x ≤ 2*c) : fold c x ≤ c := by
  unfold fold
  omega

theorem fold_parity {x y : ℕ} (c : ℕ) (h : x % 2 ≠ y % 2) :
    fold c x % 2 ≠ fold c y % 2 := by
  unfold fold
  omega

def wave (n c x : ℕ) := sin (fold c x * theta n)
def left (n c x : ℕ) := if x ≤ c then wave n c x else 0
def right (n c x : ℕ) := if x ≤ c then 0 else wave n c x

theorem wave_nonneg {n c x : ℕ} (hn : 0 < n) (hc : c ≤ n) (hx : x ≤ 2*c) :
    0 ≤ wave n c x := by
  have ht := positive_step hn
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((fold_bound hx).trans hc)) ht.le).trans_eq
    (full_turn hn)

theorem reflect_identity (n c x y : ℕ) :
    entry n x y =
      2 * left n c x * right n c y +
      (2 * right n c x * left n c y + entry n (fold c x) (fold c y)) := by
  let s (x : ℕ) := (fold c x : ℝ) * theta n
  have lo (j : ℕ) (h : j ≤ c) : ((j:ℝ) - c) * theta n = -s j := by
    simp only [s, fold, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  have hi (j : ℕ) (h : ¬ j ≤ c) : ((j:ℝ) - c) * theta n = s j := by
    have hj := (lt_of_not_ge h).le
    simp [s, fold, Nat.sub_eq_zero_of_le hj, Nat.cast_sub hj]
  have hea : ((x:ℝ) - y) * theta n =
      ((x:ℝ) - c) * theta n - ((y:ℝ) - c) * theta n := by ring
  have heb : ((fold c x:ℝ) - fold c y) * theta n = s x - s y := sub_mul _ _ _
  have hw (j : ℕ) : wave n c j = sin (s j) := rfl
  unfold entry left right
  rw [hea, heb, cos_sub, cos_sub]
  by_cases hx : x ≤ c <;> by_cases hy : y ≤ c
  · rw [lo _ hx, lo _ hy]
    simp [hx, hy]
  · rw [lo _ hx, hi _ hy]
    simp [hx, hy, hw]
    ring
  · rw [hi _ hx, lo _ hy]
    simp [hx, hy, hw]
    ring
  · rw [hi _ hx, hi _ hy]
    simp [hx, hy]

variable {I J : Type*} {n c r : ℕ}

def grid (n : ℕ) (x : I → ℕ) (y : J → ℕ) (i : I) (j : J) := entry n (x i) (y j)

theorem unfold_factor (hn : 0 < n) (hc : c ≤ n) {x : I → ℕ} {y : J → ℕ}
    (hx : ∀ i, x i ≤ 2*c) (hy : ∀ j, y j ≤ 2*c)
    (h : Factors (grid n (fold c ∘ x) (fold c ∘ y)) r) :
    Factors (grid n x y) (r+2) := by
  have hl (j : ℕ) (hj : j ≤ 2*c) : 0 ≤ left n c j := by
    unfold left
    split
    · exact wave_nonneg hn hc hj
    · exact le_rfl
  have hr (j : ℕ) (hj : j ≤ 2*c) : 0 ≤ right n c j := by
    unfold right
    split
    · exact le_rfl
    · exact wave_nonneg hn hc hj
  let B (i : I) (j : J) := 2 * right n c (x i) * left n c (y j) +
    entry n (fold c (x i)) (fold c (y j))
  have hb : Factors B (r+1) := h.prepend (fun i => 2 * right n c (x i))
    (fun j => left n c (y j)) (fun i => mul_nonneg zero_le_two (hr _ (hx i)))
    (fun j => hl _ (hy j)) (fun _ _ => rfl)
  exact hb.prepend (fun i => 2 * left n c (x i)) (fun j => right n c (y j))
    (fun i => mul_nonneg zero_le_two (hl _ (hx i))) (fun j => hr _ (hy j))
    (fun i j => reflect_identity n c (x i) (y j))

end RankCompetition.NR01
