module

public import LogRank.StableSelection

/-! The feature columns on a stable table have a uniform lower
bound on nonempty supports. This applies to every linear combination,
even if the coefficients have arbitrary signs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {d a : ℕ}

omit [Fintype X] in
theorem feature_scan_bound (f : X → Y → Bool) (d : ℕ) (A : Finset X) (B : Finset Y) :
    (features (block f A B) d).rank ≤ scanRank (features f d) A := by
  classical
  unfold block scanRank
  rw [features_restrict f d (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)]
  let c (w : Fin d → Option ↥B) (i : Fin d) := Option.map (Subtype.val : ↥B → Y) (w i)
  let M := (features f d).submatrix (Subtype.val : ↥A → X) id
  show (M.submatrix id c).rank ≤ M.rank
  exact M.rank_submatrix_le id c

private theorem cancel_axis {m n b p q : ℕ} (hb : 0 < b)
    (hh : m*b*p ≤ n*b*q) : m*p ≤ n*q := by
  apply Nat.le_of_mul_le_mul_right _ hb
  rwa [Nat.mul_right_comm m,Nat.mul_right_comm n]

/-- Retaining a row fraction forces retention of feature rank.
The column restriction to the full subtype uses no new directions. -/
theorem Stable.scan (h : Stable f d a) (A : Finset X) :
    A.card * (features f d).rank^a ≤
      Fintype.card X * (scanRank (features f d) A)^a := by
  have hs := h.feature A Finset.univ
  rw [Finset.card_univ] at hs
  let _ := h.right
  have hh := cancel_axis (Fintype.card_pos (α := Y)) hs
  exact hh.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (feature_scan_bound f d A Finset.univ) a))

/-- Explicit support bound prior to weakening the exponent. -/
theorem Stable.exposed_power (h : Stable f d a) {U : Finset X}
    (hu : Exposes (features f d) Finset.univ U) :
    (Fintype.card X - U.card) * (features f d).rank^a ≤
      Fintype.card X * ((features f d).rank-1)^a := by
  classical
  let A := Finset.univ \ U
  have h₁ : scanRank (features f d) A < (features f d).rank :=
    hu.decrease.trans_le ((features f d).rank_submatrix_le _ _)
  have he : A.card = Fintype.card X - U.card := by
    unfold A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  rw [← he]
  exact (h.scan A).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem linear_of_power {n m H : ℕ} (ha : 0 < a) (hh : 0 < H) (hm : m ≤ n)
    (h : (n-m)*H^a ≤ n*(H-1)^a) : n ≤ m*H := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ,pow_succ] at h
  have h₁ := Nat.pow_le_pow_left (Nat.sub_le H 1) t
  have h₂ : (n-m)*H ≤ n*(H-1) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hh t)
    rw [Nat.mul_right_comm,Nat.mul_right_comm n, Nat.mul_assoc,Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁))
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_one] at h₂
  have h₃ : n ≤ n*H := Nat.le_mul_of_pos_right _ hh
  have h₄ := Nat.mul_le_mul_right H hm
  omega

theorem Stable.exposed (h : Stable f d a) (ha : 0 < a) {U : Finset X}
    (hu : Exposes (features f d) Finset.univ U) :
    Fintype.card X ≤ U.card * (features f d).rank := by
  let _ := h.left
  exact linear_of_power ha (features_rank_pos _ _) (Finset.card_le_univ U) (h.exposed_power hu)

theorem Stable.exposed_swap (h : Stable f d a) (ha : 0 < a) {V : Finset Y}
    (hv : Exposes (features (Function.swap f) d) Finset.univ V) :
    Fintype.card Y ≤ V.card * (features (Function.swap f) d).rank :=
  h.swap.exposed ha hv

open scoped Classical in
/-- Support of the indicated polynomial on the actual input rows. -/
def featureSupport (f : X → Y → Bool) (d : ℕ) (c : (Fin d → Option Y) → ℝ) : Finset X :=
  Finset.univ.filter fun x => featureEval f d c x ≠ 0

theorem featureSupport_exposes (f : X → Y → Bool) (d : ℕ)
    {c : (Fin d → Option Y) → ℝ} (hc : ∃ x, featureEval f d c x ≠ 0) :
    Exposes (features f d) Finset.univ (featureSupport f d c) := by
  obtain ⟨x,hx⟩ := hc
  refine ⟨featureEval f d c,?_,⟨x,Finset.mem_univ _,hx⟩,fun y hy he => ?_⟩
  · rw [← Matrix.range_mulVecLin]
    exact ⟨c,rfl⟩
  exact Finset.mem_filter.mpr ⟨hy,he⟩

theorem Stable.polynomial_support (h : Stable f d a) (ha : 0 < a)
    {c : (Fin d → Option Y) → ℝ} (hc : ∃ x, featureEval f d c x ≠ 0) :
    Fintype.card X ≤ (featureSupport f d c).card * (features f d).rank :=
  h.exposed ha (featureSupport_exposes _ _ hc)

end LogRank
