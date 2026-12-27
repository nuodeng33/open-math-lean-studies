import FirstPoleTheta
import FirstPolePrimal
import FirstPoleHighLabels

/-! At a pole of the constant select the representative whose
constant coefficient is zero. Its top quotient slot loses both
the even and the first odd components under projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem zero_representative (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c) :
    ∃ d : K, A.valuation d≤1 ∧ (freeFactor x.val d).coeff 0=0 ∧
      1 < A.valuation ((origInput x.val).c-d) := by
  let w := origInput x.val
  let W := secW (AffineB.F x.val) w
  let d := -(w.t*W.coeff 0)
  have eq := (secD_low_slots (AffineB.F x.val) w (AffineB.F_top x.val)).2
  change (freeFactor x.val w.c).coeff 0=w.c+w.t*W.coeff 0 at eq
  have e : freeFactor x.val d=freeFactor x.val w.c+C (d-w.c) :=
    sub_eq_iff_eq_add'.mp (freeFactor_sub x.val d w.c)
  obtain ⟨_,_,_,_,h,_,_⟩ := scaled_divisions hc x ht
  have h0 : A.valuation d≤1 := by
    unfold d
    rw [A.valuation.map_neg]
    exact Six.times_bounded A.valuation h4 (h 0).1
  refine ⟨d,h0,?_,?_⟩
  · rw [e,coeff_add,coeff_C_zero,eq]
    unfold d
    ring
  by_contra! ne
  have bad := A.valuation.map_add_le ne h0
  rw [sub_add_cancel] at bad
  exact (not_le.mpr hp) bad

theorem quiet_projected (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) :
    let Y := AffineB.F x.val
    let T := freeFactor x.val d
    projectedAt A (parameter K) (vOf Y T) (pOf Y T) := by
  have eq : A.valuation (parameter K)=freeScale A.valuation x :=
    le_antisymm (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hu
  refine pole_quotient hc x ht h4 hd (parameter_ne K) eq hc.small ?_
  by_contra! ne
  have bad := A.valuation.map_add_le ne hd
  rw [sub_add_cancel] at bad
  exact (not_le.mpr hp) bad

theorem invisible_top (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K)) :
    let Y := AffineB.F x.val
    let T := sectionT Y (origInput x.val)
    view A (parameter K) (pOf Y T) 11=0 := by
  let Y := AffineB.F x.val
  let D := freeFactor x.val 0
  let T := sectionT Y (origInput x.val)
  have a := quiet_projected hc x ht h4 hp hu (d:=0) (by simp) 11 (by decide)
  have eq : (pOf Y D).coeff 11=(pOf Y T).coeff 11 :=
    (free_difference x.val 0).2.2.2
  have v : (vOf Y D).coeff 11=0 :=
    coeff_eq_zero_above (v_top (AffineB.F_top _) (freeFactor_center _ _)).degree.le (by decide)
  change view A (parameter K) (pOf Y D) 11=
    view A (parameter K) (pOf Y D) 8*view A (parameter K) (vOf Y D) 11 at a
  unfold view at a
  rw [eq,v,layer_zero,mul_zero] at a
  exact a

#print axioms zero_representative
#print axioms quiet_projected
#print axioms invisible_top
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
