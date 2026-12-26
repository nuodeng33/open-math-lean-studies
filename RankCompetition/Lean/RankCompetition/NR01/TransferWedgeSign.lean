module

public import RankCompetition.NR01.TransferWedgeSparse

/-! At a change of a column coordinate, a two-label overlap
determines the sign of that coordinate's determinant against
the adjacent zero. Those signs have a fixed circular order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {i j l : Fin n} {k : Fin r}

def angleTest (u : Fin n → Fin r → ℝ) (i : Fin n) (k : Fin r) (j : Fin n) :=
  u (before i) k * slack n i j - u i k * slack n (before i) j

lemma test_order (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ u i k)
    (hj : 0 < angleTest u i k j) (hl : angleTest u i k l < 0) :
    j ≠ l ∧ ¬Around i j l := by
  refine ⟨by rintro rfl;linarith,?_⟩
  intro ho
  have ht := ho.turn_pos hn
  have ha := (upper n hn).nonneg (before i)
  have hb := (upper n hn).nonneg i
  have hf : u (before i) k * turn i j l =
      slack n (before i) j * angleTest u i k l -
        slack n (before i) l * angleTest u i k j := by
    unfold turn angleTest
    ring
  have hp : 0 < u (before i) k := pos_of_mul_pos_left
    ((mul_nonneg (hu i k) (ha j)).trans_lt (sub_pos.mp hj)) (hb j)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (ha j) hl.le
  have h₂ := mul_nonneg (ha l) hj.le
  linarith only [hf,h₁,h₂,mul_pos hp ht]

lemma reduce_turn (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (ha : k ∈ rowMasks u i)
    (hb : 0 < v k j ∨ 0 < v k (after j)) (hs : (slots u v i j).card ≤ 2) :
    turn i j (after j) = v k j * angleTest u i k (after j) -
      v k (after j) * angleTest u i k j := by
  have hk : k ∈ slots u v i j :=
    mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,hb.imp (fun h => h.ne') (fun h => h.ne')⟩⟩
  let T := (slots u v i j).erase k
  have ht : T.card ≤ 1 := by unfold T;rw [card_erase_of_mem hk];omega
  have hh (x y) (hx : x = before i ∨ x = i) (hy : y = j ∨ y = after j) :
      slack n x y = u x k * v k y + ∑ t ∈ T, u x t * v t y := by
    have hsum : (∑ t ∈ slots u v i j, u x t * v t y) = slack n x y := by
      rw [he]
      apply sum_subset (subset_univ _)
      intro t _ ht
      by_contra hne
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
      apply ht
      simp only [slots,rowMasks,columnMasks,mem_inter,mem_filter,mem_univ,true_and]
      grind
    rw [← hsum]
    exact (add_sum_erase _ _ hk).symm
  have hz : (∑ t ∈ T, u (before i) t * v t j) * (∑ t ∈ T, u i t * v t (after j)) -
      (∑ t ∈ T, u i t * v t j) * (∑ t ∈ T, u (before i) t * v t (after j)) = 0 := by
    rcases T.eq_empty_or_nonempty with ht'|he'
    · simp [ht']
    obtain ⟨t,ht'⟩ := card_eq_one.mp (le_antisymm ht (card_pos.mpr he'))
    simp only [ht',sum_singleton]
    ring
  unfold turn angleTest
  rw [hh _ _ (.inl rfl) (.inl rfl),hh _ _ (.inr rfl) (.inr rfl),
    hh _ _ (.inr rfl) (.inl rfl),hh _ _ (.inl rfl) (.inr rfl)]
  linear_combination hz

end RankCompetition.NR01.Transfer.Wedge
