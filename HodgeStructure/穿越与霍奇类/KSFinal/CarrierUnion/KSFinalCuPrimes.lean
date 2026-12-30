import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum

namespace KSFinal
namespace CarrierUnion

open Finset

variable {X : Type*} [Fintype X]

/-- One positive scalar for each simultaneous choice. Each prime
detects a single coordinate even when coefficients may have either sign. -/
structure Tags (X : Type*) where
  p : X → ℕ
  prime : ∀ x, Nat.Prime (p x)
  uniq : Function.Injective p

open scoped Classical in
noncomputable def canonical (X : Type*) [Fintype X] : Tags X where
  p x := Nat.nth Nat.Prime (Fintype.equivFin X x).val
  prime _ := Nat.prime_nth_prime _
  uniq _ _ e := (Fintype.equivFin X).injective
    (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e))

namespace Tags

variable (a : Tags X)
open scoped Classical

noncomputable def token (x : X) : ℤ := (∏ y ∈ univ.erase x, a.p y : ℕ)

theorem positive (x : X) : 0 < a.token x := by
  unfold token
  exact_mod_cast prod_pos (fun y _ => (a.prime y).pos)

theorem off {x y : X} (h : x ≠ y) : (a.p x : ℤ) ∣ a.token y := by
  unfold token
  exact_mod_cast dvd_prod_of_mem a.p (show x ∈ univ.erase y from
    mem_erase.mpr ⟨h,mem_univ _⟩)

theorem own (x : X) : ¬ (a.p x : ℤ) ∣ a.token x := by
  have h : ¬ a.p x ∣ ∏ y ∈ univ.erase x, a.p y := by
    apply (Nat.prime_iff.mp (a.prime x)).not_dvd_finsetProd
    intro y m e
    exact (mem_erase.mp m).1 (a.uniq (((a.prime y).dvd_iff_eq (a.prime x).ne_one).mp e))
  unfold token
  exact_mod_cast h

noncomputable def bucket (P : X → Prop) : ℤ := ∑ x, if P x then a.token x else 0

theorem vanishes (P : X → Prop) {x : X} (h : ¬ P x) :
    (a.p x : ℤ) ∣ a.bucket P := by
  unfold bucket
  apply dvd_sum
  intro y _
  split
  · rename_i m
    exact a.off (fun e => h (e.symm ▸ m))
  exact dvd_zero _

theorem detects (P : X → Prop) {x : X} (h : P x) :
    ¬ (a.p x : ℤ) ∣ a.bucket P := by
  intro bad
  unfold bucket at bad
  rw [← add_sum_erase _ _ (mem_univ x),ite_eq_left h] at bad
  apply a.own x
  refine (dvd_add_left ?_).mp bad
  apply dvd_sum
  intro y m
  split
  · exact a.off (mem_erase.mp m).1.symm
  exact dvd_zero _

theorem bucket_pos (P : X → Prop) {x : X} (h : P x) : 0 < a.bucket P := by
  unfold bucket
  refine sum_pos' (fun i _ => ?_) ⟨x,mem_univ x,by simpa [h] using a.positive x⟩
  split
  · exact (a.positive _).le
  exact le_rfl

end Tags

end CarrierUnion
end KSFinal
