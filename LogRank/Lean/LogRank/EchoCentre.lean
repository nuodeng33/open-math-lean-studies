module

public import LogRank.EchoFrequent
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Depth in the actual multiset of column images. A point of
depth at least one over dimension plus one can be fixed before
the row, the color and the deleted columns are chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype Y] [AddCommGroup E] [Module ℝ E]

def hull (u : Y → E) (S : Finset Y) := convexHull ℝ (u '' (↑S : Set Y))

def deep (u : Y → E) (s : ℕ) :=
  {c : E | ∀ A : Finset Y, s * A.card < Fintype.card Y → c ∈ hull u Aᶜ}

theorem centre [FiniteDimensional ℝ E] [Nonempty Y] (u : Y → E)
    (hk : finrank ℝ E < s) : (deep u s).Nonempty := by
  let G := (univ : Finset (Finset Y)).filter fun A => s*A.card < Fintype.card Y
  let F := fun A : Finset Y => hull u Aᶜ
  have H (I : Finset (Finset Y)) (hi : I ⊆ G) (hc : I.card ≤ finrank ℝ E+1) :
      (⋂ A ∈ I, F A).Nonempty := by
    have hlt : (I.biUnion id).card < Fintype.card Y := by
      by_cases hn : I.Nonempty
      · have h : s * (I.biUnion id).card < s * Fintype.card Y := by
          apply (Nat.mul_le_mul_left s card_biUnion_le).trans_lt
          rw [mul_sum]
          apply lt_of_lt_of_le
            (sum_lt_sum_of_nonempty (g := fun _ => Fintype.card Y)
              hn fun A ha => (mem_filter.mp (hi ha)).2)
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hc.trans hk)
        exact Nat.lt_of_mul_lt_mul_left h
      simp [not_nonempty_iff_eq_empty.mp hn,Fintype.card_pos]
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((I.biUnion id)ᶜ).card by
      rw [card_compl]; exact Nat.sub_pos_of_lt hlt)
    refine ⟨u j,Set.mem_iInter₂.mpr fun A ha => subset_convexHull ℝ _ ⟨j,?_,rfl⟩⟩
    exact mem_compl.mpr fun hx => (mem_compl.mp hj) (mem_biUnion.mpr ⟨A,ha,hx⟩)
  obtain ⟨c,hc⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F)
    (fun _ _ => convex_convexHull _ _) H
  exact ⟨c,fun A h => Set.mem_iInter₂.mp hc A (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end LogRank.Echo
