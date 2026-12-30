module

public import LogRank.GlideIntervals

/-! A common real offset can be chosen separately for each test
using at most six words. There is no union bound over the whole cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open Literals
variable [Fintype Y]

theorem sparse_trim (hr : 64 ≤ r)
    (h : ∀ b, thin r*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y)
    (D : Finset (Fin t → Bool)) (hd : D.card ≤ 6) :
    4*(r+1)*((D.biUnion fun b => far (fun y => v y+c b) δ).card) ≤ Fintype.card Y := by
  let R := fun b => far (fun y => v y+c b) δ
  have hh : thin r*(D.biUnion R).card ≤ 6*(3*Fintype.card Y) := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    refine (sum_le_sum fun b _ => (h b).le).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6*3)
  rw [← mul_assoc, mul_assoc 6 3 (Fintype.card Y)]
  exact (Nat.mul_le_mul_right _ (show 6*3*(4*(r+1)) ≤ thin r by unfold thin; nlinarith)).trans hh

theorem realize [Nonempty Y] (hr : 64 ≤ r)
    (h : ∀ b, thin r*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y)
    (D : Finset (Fin t → Bool)) (hd : D.card ≤ 6) :
    ∃ u : ℝ, ∀ z ∈ D, ∃ e : Bool, |bit e-(u+c z)| ≤ δ := by
  let T := D.biUnion fun b => far (fun y => v y+c b) δ
  have hl := sparse_trim hr h D hd
  have hs : T.card < Fintype.card Y := by
    have hh : 2*T.card ≤ Fintype.card Y :=
      (Nat.mul_le_mul_right _ (show 2 ≤ 4*(r+1) by omega)).trans hl
    have : 0 < Fintype.card Y := Fintype.card_pos
    omega
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset Y).card by rwa [card_univ])
  refine ⟨v y,fun z hz => ?_⟩
  by_contra hn
  exact hy (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

end LogRank.Glide
