module

public import LogRank.RamseyPower

/-! A true rectangle covers at most m−1 diagonal positions. Compare
the resulting menu bound with exact binary protocol depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

open StructureCompetition LogRankConjecture
variable {g : Layer N}

theorem diagonal_shortage (hd : ∀ i, g i i = true) (hm : ¬ mono g m)
    (hk : 0 < k) (hs : k*m ≤ N) : ¬ Covers g true k := by
  intro h
  obtain ⟨A,B,h⟩ := h
  choose c hc using fun i => (h i i).mp (hd i)
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i,l,he⟩ := same_class (s := m) c (by simpa using hs)
  apply hm
  refine ⟨true,l,fun x y _ => (h _ _).mpr ⟨i,?_,?_⟩⟩
  · rw [← he x]
    exact (hc _).1
  rw [← he y]
  exact (hc _).2

theorem diagonal_cost (hd : ∀ i, g i i = true) (hm : ¬ mono g m) :
    N < 2^detCommComplexity g * m :=
  lt_of_not_ge fun hs => diagonal_shortage hd hm (Nat.two_pow_pos _) hs
    ((computes_min _).covers true)

theorem near_index (hd : ∀ i, g i i = true) (hm : ¬ mono g (homogeneousSize N)) :
    height N ≤ detCommComplexity g + height (height N) + 4 ∧
      detCommComplexity g ≤ height N + 1 := by
  refine ⟨?_,(computes_direct (by rw [Fintype.card_fin]; exact (lt_two_height N).le) g).cost_le⟩
  have hs : homogeneousSize N ≤ 16*height N := by
    have h := height_pos N
    unfold homogeneousSize halfSize
    omega
  have ht : homogeneousSize N < 2^(height (height N)+4) := by
    rw [pow_add,Nat.mul_comm]
    exact hs.trans_lt (Nat.mul_lt_mul_of_pos_left (lt_two_height _) (by decide : 0 < 16))
  have h₁ := (diagonal_cost hd hm).trans_le (Nat.mul_le_mul_left _ ht.le)
  rw [← pow_add,← add_assoc] at h₁
  by_cases hn : N = 0
  · subst N; rw [show height 0=1 by decide]; omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hn h₁)

def MenuSeparation (g : Layer N) (m : ℕ) : Prop :=
  W_inf (rectStrategy g true) (cellTarget g true) = 0 ∧
    ∀ k : ℕ, 0 < k → k*m ≤ N →
      1 ≤ menuError g true k ∧
        ∀ (I : Type) [Finite I] [Nonempty I] (S : I → Set ℝ) (K : Set ℝ) (δ : ℝ),
          MenuObservation g true S K δ →
            1-2*δ ≤ W S K k ∧ 1-4*δ ≤ W S K k - W_inf S K ∧ 1-4*δ ≤ Gamma S K

theorem stable_menus (hd : ∀ i, g i i = true) (hm : ¬ mono g m) : MenuSeparation g m := by
  refine ⟨rect_adaptive _ _,fun k hk hs => ?_⟩
  have h := diagonal_shortage hd hm hk hs
  exact ⟨(no_cover_iff_gap _ _ hk).mp h,fun _ _ _ _ _ _ ho => ho.gap hk h⟩

end LogRank.FourTree
