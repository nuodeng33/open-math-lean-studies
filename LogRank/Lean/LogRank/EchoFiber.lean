module

public import LogRank.EchoCone

/-! The affine fiber through a retained row meets the entire real
row space inside the closed unit cube only at that row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

def rigid (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (x : X) :=
  ∀ g ∈ space f, (∀ j, g j ∈ Set.Icc (0:ℝ) 1) →
    g - (bitMatrix f).row x ∈ W → g = (bitMatrix f).row x

omit [Fintype X] [Fintype Y] in
theorem points (f : X → Y → Bool) (i : X) : (bitMatrix f).row i ∈ space f :=
  Submodule.subset_span ⟨i,rfl⟩

omit [Fintype Y] in
theorem isolated (W : Submodule ℝ (Y → ℝ)) {x : X} (hx : x ∉ mobile f W) :
    rigid f W x := by
  intro g hg hb hw
  by_contra h
  apply hx
  refine mem_filter.mpr ⟨mem_univ _,_,hw,Submodule.sub_mem _ hg (points _ _),sub_ne_zero.mpr h,?_,?_⟩
  · intro y hy
    have hu := (hb y).2
    cases ha : f x y
    · rfl
    simp only [Pi.sub_apply,Matrix.row_apply,bitMatrix_apply,ha,ite_true] at hy
    linarith
  intro y hy
  have hl := (hb y).1
  cases ha : f x y
  · simp [ha] at hy
    linarith
  rfl

theorem projection (hc : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    (W : Submodule ℝ (Y → ℝ)) (hk : finrank ℝ W ≤ k) :
    (univ.filter fun x => ¬rigid f W x).card * (bitMatrix f).rank^a ≤
        fee (bitMatrix f).rank k * Fintype.card X := by
  refine le_trans ?_ (cone hc ha hr hk)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  by_contra hh
  exact (mem_filter.mp hx).2 (isolated W hh)

end LogRank.Echo
