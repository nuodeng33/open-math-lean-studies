module

public import LogRank.SpreadFlatRows

/-! The dual coloring and its elementary packing bound. -/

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

variable {C S : Finset (Word X)} {c : Word X}

def owner (C : Finset (Word X)) (c : Word X) (x : X) : X :=
  representative (key C c) (Set.rangeFactorization (key C c) x)

omit [Fintype X] in
theorem owner_value (C : Finset (Word X)) (c : Word X) (x : X) :
    key C c (owner C c x) = key C c x := representative_apply _ _

def color (C : Finset (Word X)) (c : Word X) (w : Word X) : Word X :=
  fun x => w x + w (owner C c x)

omit [Fintype X] in
theorem color_add (C : Finset (Word X)) (c u v : Word X) :
    color C c (u+v) = color C c u + color C c v := by
  funext x
  exact add_add_add_comm _ _ _ _

omit [Fintype X] in
theorem color_equal {z : Word X} (hz : z ∈ C) : color C c z = color C c c := by
  funext x
  have he := congrFun (owner_value C c x) ⟨z,hz⟩
  change c (owner C c x) + z (owner C c x) = c x + z x at he
  change z x + z (owner C c x) = c x + c (owner C c x)
  exact (show ∀ a b d e : ZMod 2, a+b = d+e → e+b = d+a by decide) _ _ _ _ he

theorem color_count (hc : C ⊆ S) (c : Word X) :
    (S.image (color C c)).card * C.card ≤ (sums S S).card := by
  let s := S.image (color C c)
  have hex (x : s) : ∃ a ∈ S, color C c a = x.val := mem_image.mp x.property
  choose t ht he using hex
  let g (z : s × C) : ↥(sums S S) :=
    ⟨t z.1 + z.2.val,in_sums (ht _) (hc z.2.property)⟩
  have hi : Function.Injective g := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have hh : t x + u.val = t y + v.val := congrArg Subtype.val h
    have hw := congrArg (color C c) hh
    rw [color_add,color_add,he,he,color_equal u.property,color_equal v.property] at hw
    have hxy : x=y := Subtype.ext (add_right_cancel hw)
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hh))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective _ hi

end LogRank.Spread
