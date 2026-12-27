module

public import LogRank.Stable

/-! Select a single nonempty subtable maximizing a weighted area.
Its area loss is at most a power of the original rank plus one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {S : Finset X} {T : Finset Y}

@[simp] theorem stable_ambient_card (A : Finset ↥S) : (ambient A).card = A.card :=
  Finset.card_map _

private def recoverIndex (A : Finset ↥S) (z : ↥(ambient A)) : ↥A :=
  ⟨(mem_ambient.mp z.property).choose,(mem_ambient.mp z.property).choose_spec.1⟩

private theorem recoverIndex_val (A : Finset ↥S) (z : ↥(ambient A)) :
    (recoverIndex A z).val.val = z.val :=
  (mem_ambient.mp z.property).choose_spec.2

theorem stableCost_ambient (f : X → Y → Bool) (d : ℕ)
    (A : Finset ↥S) (B : Finset ↥T) :
    stableCost (block f (ambient A) (ambient B)) d ≤
      stableCost (block (block f S T) A B) d := by
  have h := stableCost_restrict (block (block f S T) A B) d (recoverIndex A) (recoverIndex B)
  simp only [block,recoverIndex_val] at h
  exact h

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Compare the chosen pair with every ambient pair. For empty
competitors the cleared inequality holds automatically. -/
theorem stable_maximizer (f : X → Y → Bool) (d a : ℕ) :
    ∃ (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      ∀ (A : Finset X) (B : Finset Y),
        A.card * B.card * stableCost (block f S T) d ^ a ≤
          S.card * T.card * stableCost (block f A B) d ^ a := by
  classical
  let P : Finset (Finset X × Finset Y) :=
    Finset.univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty
  have hn : P.Nonempty := ⟨(Finset.univ,Finset.univ),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.univ_nonempty,Finset.univ_nonempty⟩⟩
  let value (p : Finset X × Finset Y) : ℝ :=
    (p.1.card * p.2.card : ℕ) / ((stableCost (block f p.1 p.2) d ^ a : ℕ) : ℝ)
  obtain ⟨⟨S,T⟩,hm,hmax⟩ := P.exists_max_image value hn
  obtain ⟨hs,ht⟩ : S.Nonempty ∧ T.Nonempty := (Finset.mem_filter.mp hm).2
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  refine ⟨S,T,hs,ht,fun A B => ?_⟩
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · let _ := hA.to_subtype
      let _ := hB.to_subtype
      have hh := hmax (A,B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,hB⟩)
      have h₁ : 0 < ((stableCost (block f A B) d ^ a : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (stableCost_pos _ _) _)
      have h₂ : 0 < ((stableCost (block f S T) d ^ a : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos (stableCost_pos _ _) _)
      have h := (div_le_div_iff₀ h₁ h₂).mp hh
      exact_mod_cast h
    simp [Finset.not_nonempty_iff_eq_empty.mp hB]
  simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- The chosen block retains the original product-of-ranks comparison,
and dominates every further restriction inside the block. -/
theorem stable_selection (f : X → Y → Bool) (d a : ℕ) :
    ∃ (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      Stable (block f S T) d a ∧
      Fintype.card X * Fintype.card Y * stableCost (block f S T) d ^ a ≤
        S.card * T.card * stableCost f d ^ a := by
  obtain ⟨S,T,hs,ht,h⟩ := stable_maximizer f d a
  refine ⟨S,T,hs,ht,⟨hs.to_subtype,ht.to_subtype,?_⟩,?_⟩
  · intro A B
    have hh := h (ambient A) (ambient B)
    rw [stable_ambient_card,stable_ambient_card] at hh
    rw [Fintype.card_coe,Fintype.card_coe]
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (stableCost_ambient f d A B) _))
  have hh := h Finset.univ Finset.univ
  rw [Finset.card_univ,Finset.card_univ] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (stableCost_restrict f d (Subtype.val : ↥(Finset.univ : Finset X) → X)
      (Subtype.val : ↥(Finset.univ : Finset Y) → Y)) _))

/-- Uniform size estimate, valid for every choice of nonnegative
integers d and a. No assumption of distinct rows or columns is used. -/
theorem stable_block (f : X → Y → Bool) (d a : ℕ) :
    ∃ (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      Stable (block f S T) d a ∧
      Fintype.card X * Fintype.card Y ≤
        S.card * T.card * ((bitMatrix f).rank+1)^(a*(2*d+1)) := by
  obtain ⟨S,T,hs,ht,hg,hh⟩ := stable_selection f d a
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  refine ⟨S,T,hs,ht,hg,?_⟩
  rw [Nat.mul_comm a,pow_mul]
  exact (Nat.le_mul_of_pos_right _ (pow_pos (stableCost_pos _ _) _)).trans
    (hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (stableCost_upper f d) _)))

/-- Each of the two side lengths separately retains the same fraction. -/
theorem stable_sides (f : X → Y → Bool) (d a : ℕ) :
    ∃ (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      Stable (block f S T) d a ∧
      Fintype.card X ≤ S.card * ((bitMatrix f).rank+1)^(a*(2*d+1)) ∧
      Fintype.card Y ≤ T.card * ((bitMatrix f).rank+1)^(a*(2*d+1)) := by
  obtain ⟨S,T,hs,ht,hg,hh⟩ := stable_block f d a
  refine ⟨S,T,hs,ht,hg,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
    rw [Nat.mul_right_comm S.card]
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_univ _)))
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  rw [← Nat.mul_assoc]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_univ _)))

end LogRank
