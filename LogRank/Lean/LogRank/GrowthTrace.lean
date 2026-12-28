module

public import LogRank.GrowthRows

/-! Trace forces dimension growth under iterated splitting. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


theorem cells_pos (hf : ¬Rich u f) : 0 < Fintype.card X * Fintype.card Y := by
  by_contra! he
  exact hf ⟨0,0,Nat.zero_le _,fun _ => by simp,he.trans (Nat.zero_le _)⟩

theorem many_large (V : Functions X) (c : ℕ) (S : Finset X)
    (h : ∀ i ∈ S, (c:ℝ) ≤ leverage V i * Fintype.card X) :
    S.card * c ≤ finrank ℝ V * Fintype.card X := by
  have hh : ∑ _ ∈ S, (c:ℝ) ≤ ∑ i, leverage V i * Fintype.card X :=
    (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (leverage_nonneg _ _) (Nat.cast_nonneg _)))
  rw [← sum_mul,leverage_sum,sum_const,nsmul_eq_mul] at hh
  exact_mod_cast hh

variable {S : ℕ → Finset Y} {L : ℕ → Functions X}

theorem lifted_dimension (hu : 0 < u) (hf : ¬Rich u f)
    (h₀ : (fun _ => (1:ℝ)) ∈ L 0)
    (hk : ∀ j < m, Fintype.card Y ≤ k*(S j).card)
    (hs : ∀ j < m, Splits f (S j) (L j) (L (j+1)))
    (hd : ∀ j < m, finrank ℝ (L (j+1)) ≤ 2^u) :
    (2^u - m*k) * (u^2)^m ≤ 2^u * finrank ℝ (L m) := by
  classical
  obtain ⟨B,hb,hg⟩ := lifted_rows hu hf h₀ hk hs hd
  let U := univ \ B
  have hc : U.card + B.card = Fintype.card X := by
    rw [← card_univ (α := X)]
    exact card_sdiff_add_card_eq_card (subset_univ B)
  have ht : U.card * (u^2)^m ≤ finrank ℝ (L m) * Fintype.card X :=
    many_large _ _ U (fun i hi => by push_cast; exact hg i (mem_sdiff.mp hi).2)
  have hm : (2^u - m*k) * Fintype.card X ≤ 2^u * U.card := by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    calc
      _ = 2^u * U.card + 2^u * B.card := by rw [← Nat.mul_add,hc]
      _ ≤ _ := Nat.add_le_add_left hb _
  apply le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_right (cells_pos hf))
  calc
    _ = (2^u - m*k) * Fintype.card X * (u^2)^m := by ring
    _ ≤ 2^u * U.card * (u^2)^m := Nat.mul_le_mul_right _ hm
    _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_assoc (2^u) (finrank ℝ _)]; exact Nat.mul_le_mul_left _ ht

end LogRank.Angle
