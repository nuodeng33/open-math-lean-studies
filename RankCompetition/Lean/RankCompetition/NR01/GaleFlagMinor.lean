module

public import RankCompetition.NR01.GaleFlagIncidence
public import RankCompetition.NR01.ShadowSideOrder

/-!
# Nonvanishing slack minors from the cubic conjugate at order 26
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace TwentySix

open Gon

variable {a b i j : Fin 26}

theorem root_zero : root (0 : Fin 26) = 1 := by
  rw [root_power,Fin.val_zero,pow_zero]

theorem root_opposite : root (13 : Fin 26) = -1 := by
  have hn : root (13 : Fin 26) ≠ 1 := by
    rw [← root_zero]
    exact (root_inj 26).ne (by decide)
  have hsq : root (13 : Fin 26) * root (13 : Fin 26) = 1 := by
    rw [← Cubic.add_root,show (13:Fin 26)+13=0 by decide,root_zero]
  apply eq_neg_of_add_eq_zero_left
  exact (mul_eq_zero.mp (show (root (13 : Fin 26)-1)*(root (13 : Fin 26)+1)=0 by
    linear_combination hsq)).resolve_left (sub_ne_zero.mpr hn)

theorem opposite_iff : root i + root j = 0 ↔ j = i+13 := by
  rw [← (root_inj 26).eq_iff,Cubic.add_root,root_opposite,mul_neg_one]
  constructor <;> intro h <;> linear_combination h

def Apart (a b : Fin 26) : Prop := a ≠ b ∧ a ≠ b+1 ∧ b ≠ a+1

def Distant (a b : Fin 26) : Prop := Apart a b ∧ b ≠ a+13

def Flat (a b i j : Fin 26) : Prop :=
  slack 26 a i * slack 26 b j = slack 26 b i * slack 26 a j

theorem cubic (hab : Apart a b) (hij : Apart i j) (h : Flat a b i j) :
    b = a+13 ∨ j = i+13 := by
  have hz : spin 26 ^ 26 = 1 :=
    (Complex.isPrimitiveRoot_exp 26 (by decide)).pow_eq_one
  have he := Cubic.third_chord (by decide : 0 < 26) (by decide)
    (is_root a) (is_root b) (is_root i) (is_root j) hz ((root_inj 26).ne hab.1.symm)
    (by rw [← Cubic.step];exact (root_inj 26).ne hab.2.1)
    (by rw [← Cubic.step];exact (root_inj 26).ne hab.2.2)
    (by rw [← Cubic.step];exact (root_inj 26).ne hij.2.1)
    (by rw [← Cubic.step];exact (root_inj 26).ne hij.2.2)
    (Cubic.slack_lines hij.1 h)
  exact he.imp opposite_iff.mp opposite_iff.mp

theorem minor_ne (hab : Distant a b) (hij : Distant i j) :
    slack 26 a i * slack 26 b j ≠ slack 26 b i * slack 26 a j := fun he =>
  (cubic hab.1 hij.1 he).elim hab.2 hij.2

theorem reverse (a : Fin 26) : a.rev = -a-1 := by
  apply sub_eq_zero.mp
  rw [show a.rev-(-a-1)=a.rev+a+1 by abel]
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_rev,Fin.val_zero]
  have h1 : (1:Fin 26).val = 1 := rfl
  rw [h1]
  omega

theorem rev_distant (h : Distant a b) : Distant a.rev b.rev := by
  rw [reverse,reverse]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro e
    exact h.1.1 (neg_injective (sub_left_inj.mp e))
  · intro e
    apply h.1.2.2
    apply neg_injective
    rw [neg_add,← sub_eq_add_neg,e,sub_add_cancel]
  · intro e
    apply h.1.2.1
    apply neg_injective
    rw [neg_add,← sub_eq_add_neg,e,sub_add_cancel]
  intro e
  apply h.2
  apply neg_injective
  rw [neg_add,show -(13:Fin 26) = 13 by decide]
  exact sub_left_inj.mp (e.trans (by abel))

theorem G_ne (hab : Distant a b) (hij : Distant i j) :
    G a i * G b j ≠ G b i * G a j := by
  rw [← rev_entry,← rev_entry,← rev_entry,← rev_entry]
  exact minor_ne (rev_distant hab) hij


end TwentySix

end RankCompetition.NR01.Gale.Flag
