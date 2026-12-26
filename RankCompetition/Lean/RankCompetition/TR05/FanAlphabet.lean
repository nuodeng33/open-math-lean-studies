module

public import RankCompetition.TR05.FanClose
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic

/-!
Use evaluation at distinct field elements to index large alphabets.
The field is used only to choose positions. The tensor calculation
remains over the reals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Alphabet

variable {t k : ℕ}

def Apart (w : I → Fin t → K) (k : ℕ) :=
  ∀ x y, x ≠ y → (univ.filter fun j => w x j = w y j).card ≤ k

open Polynomial

variable [Field K] [Fintype K] [Fintype I]

theorem rs (ht : t ≤ Fintype.card K)
    (hi : Fintype.card I ≤ (Fintype.card K)^(k+1)) :
    ∃ w : I → Fin t → K, Apart w k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (k+1) → K) by simpa using hi)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card K by simpa using ht)
  let p (i : I) := (degreeLTEquiv K (k+1)).symm (e i)
  have hp (i : I) : (p i).val.natDegree ≤ k := by
    by_cases h : (p i).val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr
      (mem_degreeLT.mp (p i).property))
  let w (i : I) (j : Fin t) := (p i).val.eval (a j)
  refine ⟨w,?_⟩
  intro x y h
  let J := univ.filter fun j => w x j = w y j
  by_contra! hn
  have hj : max (p x).val.natDegree (p y).val.natDegree < Fintype.card J := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (max_le (hp x) (hp y)) hn
  have he := eq_of_natDegree_lt_card_of_eval_eq _ _
    (a.injective.comp (Subtype.val_injective (p := fun j => j ∈ J)))
    (fun j => (mem_filter.mp j.property).2) hj
  exact h (e.injective ((degreeLTEquiv K (k+1)).symm.injective (Subtype.ext he)))

end Alphabet

end RankCompetition.TR05.Fan
