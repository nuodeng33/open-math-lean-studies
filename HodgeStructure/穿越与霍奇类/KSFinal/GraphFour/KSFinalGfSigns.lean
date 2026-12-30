import KSFinalGfBudget
import Mathlib.Data.Rat.Defs

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {J T K : Type*} {P : J → Type*}
  [Fintype J] [Fintype K] [∀ j, Fintype (P j)]

def flip (q : ℤ) : ℚ := if 2 ∣ q then 1 else -1

theorem same_sign {a b : ℤ} {z : ℚ} (nz : z ≠ 0) :
    flip a * z = flip b * z ↔ 2 ∣ a-b := by
  rw [mul_left_inj' nz]
  unfold flip
  split <;> split <;> norm_num <;> omega

def Intertwines {R C : Type*} (task : J → T) (want : K → T)
    (z : ∀ j, P j → ℤ) (L : R → C → ℚ) : Prop :=
  ∀ f : Ends T J P → ℤ, ∀ r c,
    flip (∑ j, ∑ s, z j s * (f (left task j s)+f (right task j s))) * L r c =
      flip (∑ k, (f (source P (want k))+f (sink P (want k)))) * L r c

variable (task : J → T) (want : K → T)

theorem pair_mod (a b : ℤ) : 2 ∣ (a+b)-(a-b) := by omega

theorem signs_to_balance {R C : Type*} (z : ∀ j, P j → ℤ)
    (L : R → C → ℚ) (nz : ∃ r c, L r c ≠ 0) (h : Intertwines task want z L) :
    Balance task want z := by
  obtain ⟨r,c,n⟩ := nz
  intro f
  have p := (same_sign n).mp (h f r c)
  have q : 2 ∣ (∑ j, ∑ s, z j s * (f (left task j s)+f (right task j s))) -
      ∑ j, ∑ s, z j s * jump task f j s := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro j _
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro s _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (pair_mod _ _) _
  have v : 2 ∣ (∑ k, (f (source P (want k))+f (sink P (want k)))) -
      ∑ k, out f (want k) := by
    rw [← sum_sub_distrib]
    exact dvd_sum fun _ _ => pair_mod _ _
  omega

theorem detects {I R C : Type*} [DecidableEq I] [∀ j, Nonempty (P j)]
    (w : Function.Injective want) (color : ∀ j, P j → I)
    (z : ∀ j, P j → ℤ) (L : R → C → ℚ) (nz : ∃ r c, L r c ≠ 0)
    (h : Intertwines task want z L) :
    Reserve task want color (cost color z) :=
  choose_rows task want color w ⟨z,le_rfl,signs_to_balance task want z L nz h⟩

end GraphFour
end KSFinal
