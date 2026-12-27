module

public import LogRank.Recursion
public import LogRank.LargeBlock

/-!
A rank formulation with no communication trees in the intermediate hypothesis.
The direction can depend on the table. It is fixed for all subsets on that side.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank

theorem claim_iff_half : Claim ↔ PolyHalf := by
  refine ⟨fun hc => ?_, PolyHalf.claim⟩
  obtain ⟨A, p, h⟩ := claim_iff_covers.mp hc
  refine ⟨A + 1, p, fun R X Y _ _ f hf => ?_⟩
  have hd := direction_of_covers (Nat.two_pow_pos _) (h X Y f false) (h X Y f true)
  apply hd.mono le_rfl
  rw [← mul_two, ← pow_succ, Nat.add_mul, one_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) p))
      (one_le_pow₀ (height_pos R)))

theorem menus_iff_half : PolyMenus ↔ PolyHalf :=
  claim_iff_menus.symm.trans claim_iff_half

/-- A single certificate of failure of the one-sided dichotomy
forces a lower bound for the book's discrete menu profile. -/
theorem menu_gap_of_failed_direction {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k : ℕ} (hk : 0 < k)
    (hn : ¬Direction f (((bitMatrix f).rank+1)/2) (k+k)) :
    ∃ b, 1 ≤ menuError f b k := by
  by_cases h : Covers f false k
  · exact ⟨true, (no_cover_iff_gap f true hk).mp
      (fun h' => hn (direction_of_covers hk h h'))⟩
  · exact ⟨false, (no_cover_iff_gap f false hk).mp h⟩

end LogRank
