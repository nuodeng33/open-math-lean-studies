module

public import LogRank.SpreadConditional

/-! The independent four-variable experiment for the entropic inverse theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

abbrev Four (G : Type) := (G × G) × (G × G)

def trial (a b c d : Law G) := pair (pair a b) (pair c d)

def firstSum (z : Four G) := z.1.1 + z.1.2
def across (z : Four G) := z.1.1 + z.2.1
def lastSum (z : Four G) := z.2.1 + z.2.2
def whole (z : Four G) := firstSum z + lastSum z
def halves (z : Four G) := (firstSum z,lastSum z)

theorem whole_law (a b c d : Law G) :
    law (trial a b c d) whole = plus (plus a b) (plus c d) :=
  plus_laws (pair a b) (pair c d) (fun z => z.1+z.2) (fun z => z.1+z.2)

theorem first_law (a b c d : Law G) :
    law (trial a b c d) firstSum = plus a b :=
  law_left (pair a b) (pair c d) (fun z => z.1+z.2)

theorem across_law (a b c d : Law G) :
    law (trial a b c d) across = plus a c := by
  have he := plus_laws (pair a b) (pair c d) Prod.fst Prod.fst
  rw [show law (pair a b) Prod.fst = a from law_fst _ _,
      show law (pair c d) Prod.fst = c from law_fst _ _] at he
  exact he

theorem across_pair (a b c d : Law G) :
    law (trial a b c d) (fun z => (across z,z.1.2+z.2.2)) = pair (plus a c) (plus b d) := by
  apply law_ext
  intro f
  simp only [trial,across,E_law,E_pair,E_plus]
  apply E_eq
  intro x _
  rw [E_swap]

theorem total_cross (a b c d : Law G) :
    joint (trial a b c d) whole across = H (plus a c) + H (plus b d) := by
  have he : (fun z : Four G => (whole z,across z)) =
      fun z => (across z+(z.1.2+z.2.2),across z) := by
    funext z
    unfold whole firstSum lastSum across
    rw [add_add_add_comm]
  rw [joint,he,info,← law_comp _ (fun z : Four G => (across z,z.1.2+z.2.2))
    (fun x : G × G => (x.1+x.2,x.1)),across_pair]
  exact joint_sum _ _

theorem whole_first (a b c d : Law G) :
    joint (trial a b c d) whole firstSum = H (plus a b) + H (plus c d) := by
  have he : law (trial a b c d) halves = pair (plus a b) (plus c d) :=
    law_pair (pair a b) (pair c d) (fun z => z.1+z.2) (fun z => z.1+z.2)
  have ht := joint_sum (plus a b) (plus c d)
  rw [← he,joint,info,law_comp] at ht
  exact ht

def gap (a b c d : Law G) :=
  given (trial a b c d) across whole - given (trial a b c d) across halves

theorem gap_nn (a b c d : Law G) : 0 ≤ gap a b c d := by
  unfold gap
  apply sub_nonneg.mpr
  apply condition_more
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact congrArg₂ (·+·) h₁ h₂

end LogRank.Spread
