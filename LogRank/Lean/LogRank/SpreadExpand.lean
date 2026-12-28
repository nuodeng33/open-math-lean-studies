module

public import LogRank.SpreadChange

/-! For every independent partition, an extension with cheap derivative columns exists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

def extendedBit (p : X → A) (u : X → B → ZMod 2)
    (x : X) (j : B × Word A) := decide (inflate p u j x = 1)

omit [Fintype A] [Fintype B] [Fintype X] in
theorem extended_word (p : X → A) (u : X → B → ZMod 2) :
    word (extendedBit p u) = inflate p u := by
  funext j x
  exact (show ∀ z : ZMod 2, Translates.value (decide (z = 1)) = z by decide) _

def rebase (t z : B × Word A) : B × Word A := (t.1,z.2+t.2)

theorem uniform_rebase (A B : Type) [Fintype A] [Fintype B] :
    Translates.Uniform (rebase (A := A) (B := B)) := by
  intro z w
  have he := Equiv.sum_comp (Equiv.prodCongr (Equiv.refl B) (Equiv.addLeft z.2)) w
  exact congrArg (fun v => (Fintype.card (B × Word A):ℝ) * v) he

omit [Fintype X] in
theorem rebase_count (p : X → A) (u : X → B → ZMod 2) (i : B × Word A) :
    (options rebase (word (extendedBit p u)) i).card ≤ Fintype.card B := by
  rw [extended_word]
  let g (b : B) (x : X) := (u x b + u x i.1) + i.2 (p x)
  have ge (j : B × Word A) : difference rebase (inflate p u) i j = g j.1 := by
    funext x
    simp only [difference,Pi.add_apply,inflate,rebase,g]
    rw [add_add_add_comm,← add_assoc (j.2 (p x)),bsum,zero_add]
  let S := options rebase (inflate p u) i
  have he (z : S) : ∃ b, g b = z.val := by
    obtain ⟨j,hj⟩ := option_rep _ _ _ z
    exact ⟨j.1,(ge j).symm.trans hj⟩
  choose k hk using he
  have hi : Function.Injective k := by
    intro a b h
    exact Subtype.ext ((hk a).symm.trans ((congrArg g h).trans (hk b)))
  simpa only [S,Fintype.card_coe] using Fintype.card_le_of_injective _ hi

end LogRank.Spread
