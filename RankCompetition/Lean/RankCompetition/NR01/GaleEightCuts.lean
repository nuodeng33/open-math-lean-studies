module

public import RankCompetition.NR01.GaleEightPolarity

/-!
# The three nonalternating triples
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {a b c : Label m} {i j : Fin n} {U X Y : Face m}

theorem cut_separates (hn : Viable n m) (h : Cut C.plus X Y) : C.Separates X Y := by
  obtain ⟨a,b,c,hab,hbc,h⟩ := h
  obtain ⟨r,s,hr,hs,hq⟩ := C.interpolate hab hbc
  rcases h with ⟨h₁,h₂,rfl,rfl⟩|⟨h₁,h₂,rfl,rfl⟩|⟨h₁,h₂,rfl,rfl⟩
  · apply C.separate_if hn hab hbc hq (C.pol_ne b)
    · intro j hj
      rw [C.atom_zero hj (show a ∈ _ by simp),C.atom_zero hj (show c ∈ _ by simp),
        mul_zero,mul_zero,mul_zero,zero_sub,add_zero]
      exact neg_nonpos.mpr (C.pol_nn _ _)
    intro j hj
    rw [C.atom_zero hj (show b ∈ _ by simp),mul_zero,sub_zero]
    exact add_nonneg (mul_nonneg hr (C.pol_same h₁.symm j)) (mul_nonneg hs (C.pol_same h₂ j))
  · apply C.opposite
    apply C.separate_if hn hab hbc hq (C.pol_ne b)
    · intro j hj
      rw [C.atom_zero hj (show a ∈ _ by simp),mul_zero,mul_zero,zero_sub]
      exact add_nonpos (neg_nonpos.mpr (C.pol_nn _ _))
        (mul_nonpos_of_nonneg_of_nonpos hs (C.pol_diff h₂ j))
    intro j hj
    rw [C.atom_zero hj (show b ∈ _ by simp),C.atom_zero hj (show c ∈ _ by simp),
      mul_zero,mul_zero,sub_zero,add_zero]
    exact mul_nonneg hr (C.pol_same h₁.symm j)
  apply C.opposite
  apply C.separate_if hn hab hbc hq (C.pol_ne b)
  · intro j hj
    rw [C.atom_zero hj (show c ∈ _ by simp),mul_zero,mul_zero,add_zero]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hr (C.pol_diff (Ne.symm h₁) j)).trans
      (C.pol_nn _ _))
  intro j hj
  rw [C.atom_zero hj (show a ∈ _ by simp),C.atom_zero hj (show b ∈ _ by simp),
    mul_zero,mul_zero,sub_zero,zero_add]
  exact mul_nonneg hs (C.pol_same h₂ j)

end Chart

end RankCompetition.NR01.Gale.Small
