module

public import LogRank.FibreGrowth

/-! An additive representation on each fiber of a common binary label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


def tally (x : Fin q → X) : (Fin q × X → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w (i,x i)
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

structure Model (g : (Fin q → X) → B → Bool) (a : ℕ) where
  base : X
  bits : ℕ
  size : bits ≤ a
  label : (Fin q → X) → Bits bits
  d : B → Fin q × X → ℝ
  zero : ∀ z i, d z (i,base) = 0
  reads : ∀ x y, label x = label y → ∀ z, g x z = g y z ↔ tally x (d z) = tally y (d z)

variable {g : (Fin q → X) → B → Bool} {S : Finset B}

def Model.color (M : Model g a) (S : Finset B) (x : Fin q → X) : Bits M.bits × (S → Bool) :=
  (M.label x, fun z => g x z.val)

def Model.values (M : Model g a) (S : Finset B) (x : Fin q → X) (z : S) :=
  tally x (M.d z.val)

theorem Model.same (M : Model g a) {x y} (h : M.color S x = M.color S y) :
    M.values S x = M.values S y :=
  funext fun z => (M.reads _ _ (congrArg Prod.fst h) z.val).mp (congrFun (congrArg Prod.snd h) z)

theorem Model.size_bound (M : Model g a) (S : Finset B) :
    Fintype.card (Bits M.bits × (S → Bool)) ≤ 2^(a+S.card) := by
  simp only [Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) M.size)

theorem Model.small (M : Model g a) [Fintype X] (S : Finset B) :
    (univ.image (M.values S)).card ≤ 2^(a+S.card) := by
  let f := M.color S
  let G : Set.range f → (S → ℝ) := M.values S ∘ representative f
  have he : univ.image (M.values S) ⊆ univ.image G := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨Set.rangeFactorization f x,mem_univ _,
      M.same (representative_apply f (Set.rangeFactorization f x))⟩
  apply ((card_le_card he).trans card_image_le).trans
  rw [card_univ]
  exact (Fintype.card_le_of_injective (Subtype.val : Set.range f → _)
    Subtype.val_injective).trans (M.size_bound S)

end LogRank.Fibre
