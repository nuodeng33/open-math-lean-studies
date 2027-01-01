import SeamChain

namespace Seam

/-- n denotes half of the geometric dimension. A list entry a means degree
a+1, so zero is a hyperplane. One true flag records an external copy of
the fixed hyperplane volume of the first slot's ambient prefix. -/
abbrev Ledger := ℕ → List ℕ → Bool → Prop

def Prior (l : Ledger) (n : ℕ) : Prop :=
  ∀ i, i < n → ∀ xs, l i xs false

/-- The local geometric rules on a fixed list of remaining equations. -/
structure Split (l : Ledger) : Prop where
  points : ∀ xs, l 0 xs false
  proj : ∀ n, l n [] false
  reorder : ∀ n xs ys, xs.Perm ys → l n xs false → l n ys false
  cut : ∀ n, 0 < n → Prior l n → ∀ xs j f,
    l n ((j+1)::xs) f → l n (j::xs) (!f)
  hyper : ∀ n xs, l n (0::xs) false → l n xs false
  remove : ∀ n xs j, l n (j::xs) true → l n xs false → l n (j::xs) false

variable {l : Ledger} (h : Split l) {n : ℕ} (hn : 0 < n) (hp : Prior l n)

include h hn hp

theorem down_two (xs : List ℕ) (j : ℕ) (a : l n ((j+2)::xs) false) :
    l n (j::xs) false :=
  h.cut n hn hp xs j true (h.cut n hn hp xs (j+1) false a)

theorem peel (xs : List ℕ) (i : ℕ) (a : l n ((2*i)::xs) false) :
    l n xs false := by
  induction i with
  | zero => exact h.hyper n xs a
  | succ i ih =>
    rw [Nat.mul_succ] at a
    exact ih (down_two h hn hp xs _ a)

theorem reduce_count (r i : ℕ) (a : l n (List.replicate r (2*i)) false) :
    ∀ s, s ≤ r → l n (List.replicate s (2*i)) false := by
  induction r with
  | zero =>
    intro s hs
    have : s = 0 := by omega
    rw [this]
    exact a
  | succ r ih =>
    intro s hs
    by_cases eq : s = r+1
    · rw [eq]
      exact a
    · rw [List.replicate_succ] at a
      exact ih (peel h hn hp _ _ a) s (by omega)

theorem drop_front (xs : List ℕ) (b : l n xs false) (hi lo : ℕ)
    (hlo : lo ≤ hi) (a : l n (hi::xs) false) : l n (lo::xs) false := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    rw [this]
    exact a
  | succ i ih =>
    by_cases eq : lo = i+1
    · rw [eq]
      exact a
    · exact ih (by omega) (h.remove n xs i (h.cut n hn hp xs i false a) b)

end Seam
