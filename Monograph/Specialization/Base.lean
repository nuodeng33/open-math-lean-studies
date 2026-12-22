module

public import Specialization.Dependence

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

variable {K : Type} [Field K] {O : ValuationSubring K} {a b : K}

lemma unit_survives (O : ValuationSubring K) : (1:K) ∉ O.nonunits := by
  rw [O.mem_nonunits_iff_or,inv_one]
  exact not_or.mpr ⟨one_ne_zero,not_not.mpr O.one_mem⟩

lemma small_mul (ha : a ∈ O) (hb : b ∈ O.nonunits) : a*b ∈ O.nonunits := by
  let u : O := ⟨a,ha⟩
  let v : O := ⟨b,ValuationSubring.nonunits_subset hb⟩
  have h : v ∈ IsLocalRing.maximalIdeal O := ValuationSubring.coe_mem_nonunits_iff.mp hb
  exact ValuationSubring.coe_mem_nonunits_iff.mpr ((IsLocalRing.maximalIdeal O).mul_mem_left u h)

lemma unscale (hb : b ∉ O.nonunits) : b ≠ 0 ∧ b⁻¹ ∈ O := by
  rw [O.mem_nonunits_iff_or] at hb
  exact ⟨fun eq => hb (Or.inl eq),by_contra fun h => hb (Or.inr h)⟩

variable [CharZero K]

def Fixed (S : Directions K) (a : K) := ∀ d ∈ S, d a = 0

def baseRing (O : ValuationSubring K) (S : Directions K) : Subring K where
  carrier := {z | z ∈ O ∧ Fixed S z}
  one_mem' := ⟨O.one_mem,fun d _ => d.map_one_eq_zero⟩
  zero_mem' := ⟨O.zero_mem,fun d _ => map_zero d⟩
  add_mem' := fun ha hb => ⟨O.toSubring.add_mem ha.1 hb.1,fun d hd => by
    rw [map_add,ha.2 d hd,hb.2 d hd,add_zero]⟩
  mul_mem' := fun ha hb => ⟨O.toSubring.mul_mem ha.1 hb.1,fun d hd => by
    rw [d.leibniz,ha.2 d hd,hb.2 d hd,smul_zero,smul_zero,add_zero]⟩
  neg_mem' := fun ha => ⟨O.toSubring.neg_mem ha.1,fun d hd => by rw [map_neg,ha.2 d hd,neg_zero]⟩

def nullIdeal (O : ValuationSubring K) (S : Directions K) : Ideal (baseRing O S) where
  carrier := {z | z.val ∈ O.nonunits}
  zero_mem' := O.nonunits.zero_mem
  add_mem' := fun ha hb => O.nonunits.add_mem ha hb
  smul_mem' := fun a _ hb => small_mul a.property.1 hb

theorem local_base (O : ValuationSubring K) (S : Directions K) :
    nullIdeal O S ≤ Ring.jacobson (baseRing O S) := by
  rw [←Ideal.jacobson_bot]
  intro u hu
  rw [Ideal.mem_jacobson_iff]
  intro v
  let y := v*u+1
  have good : (y:K) ∉ O.nonunits := by
    intro hit
    have small : (v:K)*u ∈ O.nonunits := small_mul v.property.1 hu
    apply unit_survives O
    have diff := O.nonunits.sub_mem hit small
    change (v:K)*u+1-v*u ∈ O.nonunits at diff
    rwa [add_sub_cancel_left] at diff
  obtain ⟨nz,mem⟩ := unscale good
  let z : baseRing O S := ⟨(y:K)⁻¹,mem,fun d hd => by
    rw [d.leibniz_inv,y.property.2 d hd,smul_zero]⟩
  have eq : z*y=1 := Subtype.ext (inv_mul_cancel₀ nz)
  refine ⟨z,?_⟩
  rw [Ideal.mem_bot,sub_eq_zero,←eq]
  unfold y at *
  ring

end
end MultiplicationBudget.Specialization
