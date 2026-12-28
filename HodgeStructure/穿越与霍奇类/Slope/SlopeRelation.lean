import SlopeDerivation
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

variable {B : Type*} [CommRing B] [Algebra K B] (R : Subring B) (y : B) (D : Derivation K B B)

/-- Existence of a nonzero Euler equation, with no finiteness
assumption on the parameter degrees of the coefficients. -/
theorem equation [IsDomain B] [CharZero B] (hr : ∀ x ∈ R, D x ∈ R)
    (hi : IsIntegral R y) :
    ∃ (N : ℕ) (u : Fin N → B), (∀ i, u i ∈ R) ∧ (∃ i, u i ≠ 0) ∧
      ∑ i, u i * D^[i.val] y = 0 := by
  obtain ⟨u,hne,hu,hd⟩ := multiplier R y D hr hi
  let L := Algebra.adjoin R {y}
  let _ : Module.Finite R L := Algebra.finite_adjoin_simple_of_isIntegral hi
  let n := Module.finrank R L + 1
  choose e he using iterates R y D hr hu hd
  let m := ∑ i : Fin n, e i.val
  have hz (i : Fin n) : u^m * D^[i.val] y ∈ L := by
    have hle : e i.val ≤ m :=
      single_le_sum (f := fun i : Fin n => e i.val) (fun i _ => Nat.zero_le _) (mem_univ i)
    have h := mul_mem (pow_mem hu (m-e i.val)) (he i.val)
    rwa [← mul_assoc,pow_sub_mul_pow _ hle] at h
  let V := fun i : Fin n => (⟨_,hz i⟩ : L)
  have hnot : ¬ LinearIndependent R V := by
    intro h
    have hlt := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hlt
    exact (Nat.lt_succ_self _).not_ge hlt
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨n,fun j => (c j:B),fun j => (c j).property,⟨i,fun heq => hi (Subtype.ext heq)⟩,?_⟩
  have hv := congrArg L.val hc
  rw [map_sum,map_zero] at hv
  apply (mul_eq_zero.mp (show u^m * (∑ i : Fin n, (c i:B)*D^[i.val] y) = 0 from ?_)).resolve_left
    (pow_ne_zero _ hne)
  rw [Finset.mul_sum,← hv]
  apply sum_congr rfl
  intro i _
  change u^m * ((c i:B) * D^[i.val] y) = (c i:B) * (u^m * D^[i.val] y)
  ring

theorem series_charZero [CharZero K] : CharZero K⟦X⟧ := by
  constructor
  intro n m h
  have ht := congrArg (PowerSeries.constantCoeff (R := K)) h
  rw [map_natCast,map_natCast] at ht
  exact Nat.cast_injective (R := K) ht

theorem OrderFn.equation [CharZero K] (g : OrderFn K) {f : K⟦X⟧} (hf : g.Root f) :
    ∃ (N : ℕ) (u : Fin N → K⟦X⟧), (∀ i, u i ∈ g.regular) ∧ (∃ i, u i ≠ 0) ∧
      ∑ i, u i * euler^[i.val] f = 0 := by
  let _ : CharZero K⟦X⟧ := series_charZero
  exact PoleSequence.equation g.regular f euler (fun _ => g.regular_euler) (g.integral hf)

end PoleSequence
end
