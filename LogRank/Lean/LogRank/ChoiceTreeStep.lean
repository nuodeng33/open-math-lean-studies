module

public import LogRank.ChoiceTreeInside
public import LogRank.ChoiceCoreBounds

/-! One selector increases the forbidden log loss threefold, with no change to the mask budget or error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  {f : X → Y → Bool} {g : A → B → Bool}

theorem propagate (hf : Mixed f (b+8)) (hc : b+1 ≤ 4*c) (hg : Resists g k c) :
    Resists (gate f g) k b := by
  intro R S hr hs p F hF
  obtain ⟨U,V,hu,hv,l,e,he⟩ := inside hf hc g hr hs
  obtain ⟨i,j,hij⟩ := hg U V hu hv (onInputs l e p) _ (onInputs_mem l e hF)
  refine ⟨l i,e j,?_⟩
  simpa only [Paths.signed,of_apply,he] using hij

theorem grow (hf : Mixed f (3*c+8)) (hc : 1 ≤ c) (hg : Resists g k c) :
    Resists (gate f g) k (3*c) :=
  propagate hf (by omega) hg

end LogRank.ChoiceTree
