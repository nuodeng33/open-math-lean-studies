module

public import LogRank.StableCriterion

/-! Eliminating the auxiliary feature ranks at degree zero gives
a formulation using one density comparison and the ordinary rank
of a single submatrix. This is an equivalence only. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {d a b : ℕ}

theorem Stable.weaken (h : Stable f d a) (hb : b ≤ a) : Stable f d b := by
  let _ := h.left
  let _ := h.right
  refine ⟨h.left,h.right,fun A B => ?_⟩
  have hh := h.optimal A B
  have ht : stableCost (block f A B) d ≤ stableCost f d :=
    stableCost_restrict f d (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (stableCost_pos f d) (a-b))
  rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hb]
  apply hh.trans
  rw [Nat.mul_assoc (Fintype.card X * Fintype.card Y),show stableCost (block f A B) d^a =
    stableCost (block f A B) d^b * stableCost (block f A B) d^(a-b) by
      rw [← pow_add,Nat.add_sub_of_le hb]]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

theorem features_zero_rank [Nonempty X] (f : X → Y → Bool) : (features f 0).rank = 1 :=
  le_antisymm (by simpa using features_rank f 0) (features_rank_pos f 0)

theorem stableCost_zero [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    stableCost f 0 = stableRank f := by
  unfold stableCost
  rw [features_zero_rank,features_zero_rank,one_mul,mul_one]

theorem stable_zero_iff [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (a : ℕ) :
    Stable f 0 a ↔ ∀ (S : Finset X) (T : Finset Y), S.card*T.card*stableRank f^a ≤
      Fintype.card X * Fintype.card Y * stableRank (block f S T)^a := by
  refine ⟨fun h => h.rank,fun h => ⟨inferInstance,inferInstance,?_⟩⟩
  intro S T
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · let _ := hs.to_subtype
      let _ := ht.to_subtype
      rw [stableCost_zero,stableCost_zero]
      exact h S T
    simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- A single rank drop with strictly better area than the prescribed
rank-ratio power. The exponent is evaluated at the actual rank. -/
def PolyDenseDrop : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
    ∃ (S : Finset X) (T : Finset Y),
      Fintype.card X * Fintype.card Y * stableRank (block f S T)^(A * height (bitMatrix f).rank ^ p) <
        S.card*T.card*(bitMatrix f).rank^(A * height (bitMatrix f).rank ^ p)

theorem claim_iff_dense_drop : Claim ↔ PolyDenseDrop := by
  rw [claim_iff_stable 0]
  constructor
  · rintro ⟨A,p,h⟩
    refine ⟨A,p,fun X Y _ _ _ _ f hf => ?_⟩
    by_contra! hbad
    have hs : Stable f 0 (A * height (bitMatrix f).rank ^ p) := by
      apply (stable_zero_iff f _).mpr
      rw [show stableRank f = (bitMatrix f).rank from max_eq_right (by omega)]
      exact hbad
    have hh := h _ _ _ f le_rfl hs
    omega
  rintro ⟨A,p,h⟩
  refine ⟨A,p,fun R X Y _ _ f hr hs => ?_⟩
  by_contra! hbad
  let _ := hs.left
  let _ := hs.right
  obtain ⟨S,T,he⟩ := h X Y f hbad
  have hx := (hs.weaken (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (height_mono hr) p))).rank S T
  rw [show stableRank f = (bitMatrix f).rank from max_eq_right (by omega)] at hx
  exact he.not_ge hx

theorem dense_drop_strict {S : Finset X} {T : Finset Y}
    (h : Fintype.card X * Fintype.card Y * stableRank (block f S T)^a <
      S.card * T.card * (bitMatrix f).rank^a) :
    S.Nonempty ∧ T.Nonempty ∧ (bitMatrix (block f S T)).rank < (bitMatrix f).rank := by
  have hp : 0 < S.card*T.card := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at h
    exact (Nat.not_lt_zero _ h)
  have hx := Nat.pos_of_mul_pos_right hp
  have hy := Nat.pos_of_mul_pos_left hp
  refine ⟨Finset.card_pos.mp hx,Finset.card_pos.mp hy,?_⟩
  by_contra! hr
  apply h.not_ge
  exact Nat.mul_le_mul (Nat.mul_le_mul (Finset.card_le_univ S) (Finset.card_le_univ T))
    (Nat.pow_le_pow_left (hr.trans (le_max_right _ _)) _)

end LogRank
