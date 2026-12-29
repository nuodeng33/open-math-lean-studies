module

public import LogRank.BoardAxis

/-! For each fixed endpoint at most two to the word length selectors fail all tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

abbrev Word (s : ℕ) := Fin s → Fin 4

def prototype (x₀ : X) (g : Row s X → B → Bool) (z : B) :=
  representative (label x₀ g) (Set.rangeFactorization (label x₀ g) z)

def difficult (x₀ : X) (g : Row s X → B → Bool) (z : B) (j : Fin s) :=
  univ.filter (Rise (delta g z (prototype x₀ g z) j))

def miss (x₀ : X) (g : Row s X → B → Bool) (z : B) (w : Word s) :=
  ∀ j, w j ∈ difficult x₀ g z j

theorem small (x₀ : X) (g : Row s X → B → Bool) (z : B) (j : Fin s) :
    (difficult x₀ g z j).card ≤ 2 :=
  two_rises x₀ _ (unit_interval _ _ _) _ fun _ hi => (mem_filter.mp hi).2

theorem misses (x₀ : X) (g : Row s X → B → Bool) (z : B) :
    (univ.filter (miss x₀ g z)).card ≤ 2^s := by
  let S := univ.filter (miss x₀ g z)
  let p (w : S) (j : Fin s) : difficult x₀ g z j :=
    ⟨w.val j,(mem_filter.mp w.property).2 j⟩
  have hp : Function.Injective p := by
    intro w w' he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have hh := Fintype.card_le_of_injective p hp
  rw [Fintype.card_coe,Fintype.card_pi] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∏ _j : Fin s, 2 := by
      apply Finset.prod_le_prod
      intro j _
      rw [Fintype.card_coe]
      exact small _ _ _ _
    _ = _ := by simp

theorem predict (x₀ : X) (z : B) (j : Fin s) (i : Fin 4) (hi : i ∉ difficult x₀ g z j) :
    ∃ b : Bool, ∀ x, (g (j,axis x₀ i x) z ^^ g (j,axis x₀ i x) (prototype x₀ g z)) = b := by
  refine ⟨_,fun x => axis_equal (z := z) (w := prototype x₀ g z) (x₀ := x₀) ?_ j i ?_ x⟩
  · exact (representative_apply _ (Set.rangeFactorization (label x₀ g) z)).symm
  · exact fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

end LogRank.Switchboard
