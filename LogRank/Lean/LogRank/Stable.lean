module

public import LogRank.Patch

/-! A density normalization by the ordinary rank and the two
polynomial feature ranks. The same subtable optimizes all three
rank-retention estimates. Neither distinctness nor positive ordinary
rank is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y U V : Type} {f : X → Y → Bool} {d a : ℕ}

/-- The ordinary rank is floored at one to include all-zero tables. -/
def stableRank (f : X → Y → Bool) : ℕ := max 1 (bitMatrix f).rank

def stableCost (f : X → Y → Bool) (d : ℕ) : ℕ :=
  stableRank f * ((features f d).rank * (features (Function.swap f) d).rank)

/-- The full table maximizes area divided by the a-th power of the
product of the three rank parameters. Clearing denominators permits
testing even empty restrictions. -/
structure Stable [Fintype X] [Fintype Y] (f : X → Y → Bool) (d a : ℕ) : Prop where
  left : Nonempty X
  right : Nonempty Y
  optimal : ∀ (A : Finset X) (B : Finset Y),
    A.card * B.card * stableCost f d ^ a ≤
      Fintype.card X * Fintype.card Y * stableCost (block f A B) d ^ a

theorem stableRank_pos (f : X → Y → Bool) : 0 < stableRank f :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem features_rank_pos [Finite X] [Nonempty X] [Fintype Y] (f : X → Y → Bool) (d : ℕ) :
    0 < (features f d).rank := by
  classical
  rw [← Matrix.finrank_span_range_row]
  obtain ⟨x⟩ := ‹Nonempty X›
  have hm := Submodule.subset_span (R := ℝ)
    (show (features f d).row x ∈ Set.range (features f d).row from Set.mem_range_self _)
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_,hm⟩,?_⟩
  intro h
  exact features_row_ne_zero f d x (congrArg Subtype.val h)

variable [Fintype X] [Fintype Y]

theorem stableCost_pos [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (d : ℕ) :
    0 < stableCost f d :=
  Nat.mul_pos (stableRank_pos f)
    (Nat.mul_pos (features_rank_pos f d) (features_rank_pos (Function.swap f) d))

theorem stableCost_swap (f : X → Y → Bool) (d : ℕ) :
    stableCost (Function.swap f) d = stableCost f d := by
  unfold stableCost stableRank
  rw [swap_rank f]
  congr 1
  exact Nat.mul_comm _ _

theorem Stable.swap (h : Stable f d a) : Stable (Function.swap f) d a := by
  refine ⟨h.right,h.left,fun B A => ?_⟩
  rw [stableCost_swap f,
    show block (Function.swap f) B A = Function.swap (block f A B) from rfl,
    stableCost_swap (block f A B),Nat.mul_comm B.card,Nat.mul_comm (Fintype.card Y)]
  exact h.optimal A B

omit [Fintype X] in
theorem stableRank_restrict [Fintype V] (f : X → Y → Bool) (l : U → X) (r : V → Y) :
    stableRank (fun i j => f (l i) (r j)) ≤ stableRank f :=
  max_le_max_left _ (rank_pullInputs f l r)

theorem stableCost_restrict [Fintype U] [Fintype V] (f : X → Y → Bool)
    (d : ℕ) (l : U → X) (r : V → Y) :
    stableCost (fun i j => f (l i) (r j)) d ≤ stableCost f d :=
  Nat.mul_le_mul (stableRank_restrict f l r)
    (Nat.mul_le_mul (features_rank_restrict f d l r)
      (features_rank_restrict (Function.swap f) d r l))

theorem stableCost_upper (f : X → Y → Bool) (d : ℕ) :
    stableCost f d ≤ ((bitMatrix f).rank+1)^(2*d+1) := by
  have hc := features_rank (Function.swap f) d
  rw [swap_rank] at hc
  have hr : stableRank f ≤ (bitMatrix f).rank+1 := max_le (by omega) (Nat.le_succ _)
  rw [pow_succ',two_mul,pow_add]
  exact Nat.mul_le_mul hr (Nat.mul_le_mul (features_rank f d) hc)

/-- Drop the factors that cannot increase under restriction. -/
private theorem retain_factor {x y b c u v : ℕ}
    (h : x*(b*u)^a ≤ y*(c*v)^a) (hu : 0 < u) (hv : v ≤ u) :
    x*b^a ≤ y*c^a := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hu a)
  rw [Nat.mul_assoc,Nat.mul_assoc,← mul_pow,← mul_pow]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) _))

theorem Stable.rank (h : Stable f d a) (A : Finset X) (B : Finset Y) :
    A.card*B.card*stableRank f^a ≤
      Fintype.card X * Fintype.card Y * stableRank (block f A B)^a := by
  let _ := h.left
  let _ := h.right
  exact retain_factor (h.optimal A B)
    (Nat.mul_pos (features_rank_pos f d) (features_rank_pos (Function.swap f) d))
    (Nat.mul_le_mul (features_rank_restrict f d (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y))
      (features_rank_restrict (Function.swap f) d (Subtype.val : ↥B → Y) (Subtype.val : ↥A → X)))

theorem Stable.feature (h : Stable f d a) (A : Finset X) (B : Finset Y) :
    A.card*B.card*(features f d).rank^a ≤
      Fintype.card X * Fintype.card Y * (features (block f A B) d).rank^a := by
  let _ := h.left
  let _ := h.right
  have hh := h.optimal A B
  unfold stableCost at hh
  rw [mul_left_comm (stableRank f),mul_left_comm (stableRank (block f A B))] at hh
  exact retain_factor hh
    (Nat.mul_pos (stableRank_pos f) (features_rank_pos (Function.swap f) d))
    (Nat.mul_le_mul (stableRank_restrict f (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y))
      (features_rank_restrict (Function.swap f) d (Subtype.val : ↥B → Y) (Subtype.val : ↥A → X)))

theorem Stable.feature_swap (h : Stable f d a) (A : Finset X) (B : Finset Y) :
    A.card*B.card*(features (Function.swap f) d).rank^a ≤
      Fintype.card X * Fintype.card Y * (features (Function.swap (block f A B)) d).rank^a := by
  rw [Nat.mul_comm A.card,Nat.mul_comm (Fintype.card X)]
  exact h.swap.feature B A

/-- Relative density exceeding (s/R)^a forces ordinary rank greater
than s, whenever s is positive. -/
theorem Stable.rank_gt (h : Stable f d a) (A : Finset X) (B : Finset Y)
    {s : ℕ} (hs : 0 < s)
    (ha : Fintype.card X * Fintype.card Y * s^a < A.card*B.card*(bitMatrix f).rank^a) :
    s < (bitMatrix (block f A B)).rank := by
  by_contra! he
  apply ha.not_ge
  have hb : stableRank (block f A B) ≤ s := max_le hs he
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans
    ((h.rank A B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))

theorem Stable.feature_gt (h : Stable f d a) (A : Finset X) (B : Finset Y)
    {s : ℕ} (ha : Fintype.card X * Fintype.card Y * s^a < A.card*B.card*(features f d).rank^a) :
    s < (features (block f A B) d).rank := by
  by_contra! he
  exact ha.not_ge ((h.feature A B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))

end LogRank
