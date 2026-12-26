module
public import Ch3Shift.SexticRows
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.ComputeDegree

/-! The degree-six polynomial and both coprimality checks in Section 3.7. -/
@[expose] public section
namespace MultiplicationBudget.Ch3Shift
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

abbrev F := ZMod 29
def reduced : F[X] := Ch3Shift.primitivePart X

theorem map_part {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) :
    φ (Ch3Shift.primitivePart x) = Ch3Shift.primitivePart (φ x) := by
  simp [Ch3Shift.primitivePart,map_ofNat]

theorem degree_mod : reduced.natDegree = 6 := by
  unfold reduced Ch3Shift.primitivePart
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree!
  · simp [coeff_X_pow,coeff_X]
    decide

theorem rabin_checks :
    reduced ∣ X ^ (29 ^ 6 : ℕ) - X ∧
      IsCoprime reduced (X ^ (29 ^ 2 : ℕ) - X) ∧
      IsCoprime reduced (X ^ (29 ^ 3 : ℕ) - X) := by
  let I : Ideal F[X] := Ideal.span {reduced}
  let Q := F[X] ⧸ I
  let π : F[X] →+* Q := Ideal.Quotient.mk I
  have hp : (29 : Q) = 0 := by
    have hp₀ : (29 : F) = 0 := by decide
    have hp₁ : (29 : F[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) hp₀
    simpa only [map_ofNat,map_zero] using congrArg π hp₁
  have hh : Ch3Shift.primitivePart (π X) = 0 := by
    rw [←map_part]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton reduced))
  have div (z : F[X]) (h : π z = 0) : reduced ∣ z :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have cop (n : ℕ) (u : F[X]) (h : π u * ((π X)^n - π X) = 1) :
      IsCoprime reduced (X^n - X) := by
    obtain ⟨t,ht⟩ := div (1-u*(X^n-X)) (by
      rw [map_sub,map_one,map_mul,map_sub,map_pow,h,sub_self])
    refine ⟨t,u,?_⟩
    rw [mul_comm t,←ht,sub_add_cancel]
  obtain ⟨h₆,h₂,h₃⟩ := frobenius_relations (π X) hp hh
  refine ⟨div _ ?_,cop _ (u2 X) ?_,cop _ (u3 X) ?_⟩
  · rw [map_sub,map_pow,h₆,sub_self]
  · simpa only [u2,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] using h₂
  · simpa [u3,map_ofNat] using h₃

theorem reduced_irreducible : Irreducible reduced := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime',degree_mod,
    show Nat.card F = 29 by simp [F,Nat.card_eq_fintype_card]]
  obtain ⟨h₆,h₂,h₃⟩ := rabin_checks
  refine ⟨by decide,h₆,?_⟩
  intro p hp hd
  have ht : p ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hs : ∀ k : Fin 7, k.val.Prime → k.val ∣ 6 → k.val = 2 ∨ k.val = 3 := by decide
  rcases hs ⟨p,by omega⟩ hp hd with he|he
  · change p=2 at he
    subst p
    exact h₃
  · change p=3 at he
    subst p
    exact h₂

theorem reduced_published_irreducible : Irreducible (published (X : F[X])) := by
  rw [twice]
  apply irreducible_mul_iff.mpr
  refine Or.inr ⟨reduced_irreducible,?_⟩
  have h : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr (by decide)
  simpa only [map_ofNat] using h.map (C : F →+* F[X])

#print axioms degree_mod
#print axioms rabin_checks
#print axioms reduced_irreducible
#print axioms reduced_published_irreducible
end
end MultiplicationBudget.Ch3Shift
