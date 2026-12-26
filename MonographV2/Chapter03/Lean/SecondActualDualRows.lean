import BRowScheme
import PencilActualMap
import Mathlib.Algebra.DualNumber

/-! The first square-zero direction over the actual field of the second
pencil. Neither the first-direction source nor any low row is discarded. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.OrderedB MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 980000
set_option maxRecDepth 18000

@[instance_reducible] def secondDualRatAlgebra (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  ((algebraMap T (DualNumber T)).comp (algebraMap ℚ T)).toAlgebra

def twoSlots {T : Type} [CommRing T] : T[X] →+* DualNumber T where
  toFun p := ⟨p.coeff 0,p.coeff 1⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext
    · change (1:T[X]).coeff 0=1
      simp
    · change (1:T[X]).coeff 1=0
      rw [coeff_one,ite_eq_right (by decide)]
  map_add' p q := by
    ext
    · exact coeff_add p q 0
    · exact coeff_add p q 1
  map_mul' p q := by
    ext
    · change (p*q).coeff 0=p.coeff 0*q.coeff 0
      simp [coeff_mul]
    · change (p*q).coeff 1=p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0
      rw [coeff_mul,show Finset.antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
      simp

def secondDualTargetLabels {T : Type} [CommRing T] (y : AffineB.Labels T) (j : Fin 31) :
    DualNumber T := if j.val%2=0 then ⟨y j,0⟩ else ⟨0,y j⟩

theorem dual_first_coefficients {T : Type} [CommRing T] (z : AffineB.Labels T) :
    values (AffineB.F (twoSlots ∘ lift src₁ z)) = secondDualTargetLabels (G₀ z) := by
  rw [←AffineB.map_F]
  funext j
  rw [values,coeff_map]
  change (⟨(rawOne z j).coeff 0,(rawOne z j).coeff 1⟩ : DualNumber T) =
    secondDualTargetLabels (G₀ z) j
  by_cases h : j.val%2=0
  · rw [show secondDualTargetLabels (G₀ z) j =
        (⟨G₀ z j,0⟩ : DualNumber T) from ite_eq_left h]
    have hj : G₀ z j = (rawOne z j).coeff 0 := by unfold G₀ dst₁; rw [h]
    exact Prod.ext hj.symm (raw_coeff_zero z j 1 (by omega))
  · rw [show secondDualTargetLabels (G₀ z) j =
        (⟨0,G₀ z j⟩ : DualNumber T) from ite_eq_right h]
    have hj : G₀ z j = (rawOne z j).coeff 1 := by unfold G₀ dst₁; rw [show j.val%2=1 by omega]
    exact Prod.ext (raw_coeff_zero z j 0 (by omega)) hj.symm

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

def secondOriginalRawLabels := scale src₂ trueParam trueNormalized
def secondOriginalTargetLabels := scale dst₂ trueParam (trueLabels familyTwo familyTwo_injective)
def secondOriginalDualSource := twoSlots ∘ lift src₁ secondOriginalRawLabels
def secondOriginalDualTarget := NormalB.target (secondDualTargetLabels secondOriginalTargetLabels)
def secondOriginalDualRow := origInput secondOriginalDualSource

theorem secondOriginalDual_target_eq :
    AffineB.F secondOriginalDualSource = secondOriginalDualTarget := by
  apply (AffineB.output_iff _ _).mpr
  rw [secondOriginalDualSource,dual_first_coefficients,secondOriginalRawLabels,true_unscaledTwo]
  rfl

theorem secondOriginalDual_rows_zero : rows secondOriginalDualTarget secondOriginalDualRow = 0 := by
  rw [←secondOriginalDual_target_eq]
  exact original_rows secondOriginalDualSource

theorem secondOriginalDual_recover :
    recover secondOriginalDualTarget secondOriginalDualRow = secondOriginalDualSource := by
  rw [←secondOriginalDual_target_eq]
  exact recover_extract secondOriginalDualSource

def secondOriginalEvenRow : RowInput PencilSource :=
  let w := secondOriginalDualRow
  ⟨w.a.fst,w.b.fst,w.d.fst,w.f.fst,w.g.fst,w.x.fst,w.t.fst,w.u.fst,w.c.fst,w.s.fst,w.r.fst⟩
def secondOriginalOddRow : RowInput PencilSource :=
  let w := secondOriginalDualRow
  ⟨w.a.snd,w.b.snd,w.d.snd,w.f.snd,w.g.snd,w.x.snd,w.t.snd,w.u.snd,w.c.snd,w.s.snd,w.r.snd⟩

#print axioms dual_first_coefficients
#print axioms secondOriginalDual_target_eq
#print axioms secondOriginalDual_rows_zero
#print axioms secondOriginalDual_recover
end
end MultiplicationBudget.BReflection.Semilinear
