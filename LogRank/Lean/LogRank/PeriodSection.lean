module

public import LogRank.PeriodPrices
public import LogRank.RowCodesReduced

/-! Carry the original row set and the actual surviving columns into a translate of a subgroup. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}
variable {H : AddSubgroup G} {x : G}

def window (B : Finset G) (H : AddSubgroup G) (x : G) :=
  univ.filter fun y : H => x+y.val ∈ B

def shift (H : AddSubgroup G) (x : G) (y : H) := x + y.val

def onCoset (f : X → G → Bool) (H : AddSubgroup G) (x : G) (a : X) (y : H) :=
  f a (shift H x y)

omit [Fintype G] in
theorem binary_in (hG : Spread.Binary G) (H : AddSubgroup G) : Spread.Binary H :=
  fun y => Subtype.ext (hG y.val)

omit [Fintype G] in
theorem Fast.inside (hf : Fast f c) (H : AddSubgroup G) (x : G) :
    Fast (onCoset f H x) c := by
  intro a
  have ht := (hf a.val).pullInputs (id : X → X) (shift H x)
  refine (show (fun u v => Translates.change (a.val+·) f u (shift H x v)) =
    Translates.change (a+·) (onCoset f H x) from ?_) ▸ ht
  funext u v
  simp only [Translates.change,onCoset,shift,AddSubgroup.coe_add,add_left_comm a.val]

omit [Fintype G] in
theorem shift_injective (H : AddSubgroup G) (x : G) : Function.Injective (shift H x) :=
  fun _ _ he => Subtype.ext (add_left_cancel he)

theorem subgroup_count (H : AddSubgroup G) :
    Fintype.card H = (points H).card := by
  let g := (Subtype.val : H → G)
  have he : univ.image g = points H := by
    ext y
    rw [mem_image,mem_points]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact a.property
    exact fun hy => ⟨⟨y,hy⟩,mem_univ _,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective,card_univ]

theorem window_count (hG : Spread.Binary G) (B : Finset G) (H : AddSubgroup G) (x : G) :
    (window B H x).card = (sectionAt B H x).card := by
  have he : (window B H x).image (shift H x) = sectionAt B H x := by
    ext y
    rw [mem_image,sectionAt,mem_filter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨(mem_filter.mp ha).2,?_⟩
      rw [shift,← add_assoc,hG x,zero_add]
      exact a.property
    rintro ⟨hy,hh⟩
    exact ⟨⟨_,hh⟩,mem_filter.mpr ⟨mem_univ _,by simpa only [← add_assoc,hG x,zero_add]⟩,
      by simp only [shift,← add_assoc,hG x,zero_add]⟩
  rw [← he,card_image_of_injective _ (shift_injective _ _)]

theorem coset_size (f : X → G → Bool) (A : Finset X) (B : Finset G)
    (H : AddSubgroup G) (x : G) :
    size (onCoset f H x) A (window B H x) ≤ size f A B := by
  let g (y : window B H x) : B := ⟨shift H x y,(mem_filter.mp y.property).2⟩
  exact (grid f A B).rank_submatrix_le id g

end LogRank.Periods
