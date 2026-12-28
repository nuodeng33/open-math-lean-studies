module

public import LogRank.NoPinnedCriterion

/-! Preservation of row parallelograms. Boolean tests uniformly
within 1/4 of an affine column form have this property, with a strict
inequality and no dependence on the coefficient magnitudes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}
variable {u : X → Bool} {c : Bool}

def Quad (u : X → Bool) (x y z w : X) :=
  bit (u x)+bit (u y) = bit (u z)+bit (u w)

def Preserves (f : X → Y → Bool) (u : X → Bool) :=
  ∀ x y z w, (∀ j, Quad (fun x => f x j) x y z w) → Quad u x y z w

def NearAffine [Fintype Y] (f : X → Y → Bool) (u : X → Bool) :=
  ∃ (a : ℝ) (v : Y → ℝ), ∀ x, |bit (u x) - (a + ∑ j, v j * bit (f x j))| < 1/4

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

theorem Preserves.row (hu : Preserves f u) {x y : X} (he : f x = f y) : u x = u y := by
  have h := hu x x x y (fun j => by simp [Quad,he])
  exact bit_inj (add_left_cancel h)

theorem small_quad (p q r s : Bool)
    (h : |bit p+bit q-(bit r+bit s)| < 1) :
    bit p+bit q = bit r+bit s := by
  cases p <;> cases q <;> cases r <;> cases s <;> norm_num [bit] at *

theorem NearAffine.preserves [Fintype Y] (hu : NearAffine f u) : Preserves f u := by
  obtain ⟨a,v,hv⟩ := hu
  intro x y z w h
  have he : (∑ j, v j * bit (f x j)) + (∑ j, v j * bit (f y j)) =
      (∑ j, v j * bit (f z j)) + (∑ j, v j * bit (f w j)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add,← mul_add]
    exact congrArg (v i * ·) (h i)
  apply small_quad
  rw [abs_lt]
  constructor <;> linarith only [he,(abs_lt.mp (hv x)).1,(abs_lt.mp (hv x)).2,
    (abs_lt.mp (hv y)).1,(abs_lt.mp (hv y)).2,(abs_lt.mp (hv z)).1,(abs_lt.mp (hv z)).2,
    (abs_lt.mp (hv w)).1,(abs_lt.mp (hv w)).2]

end LogRank.Literals
