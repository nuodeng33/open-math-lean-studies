import FirstPoleTiedPoleLink
import FirstPoleTiedSlope

/-! The two rows cancel the displacement of the affine variable. No division by a coordinate tending to zero is used. -/
namespace MultiplicationBudget.BReflection.Balanced.Away
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000
open Sparse

variable {K F : Type} [CommRing K] [CommRing F]

def wedge (w : Fin 11 → K) (p q : IP) :=
  sample w M9*sample w q-sample w M10*sample w p

def obstruction (w : Fin 11 → K) :=
  fragment 1 1 w 0 4*wedge w X9 X10 +
    20*w 0*w 1*(162*(sample w M9*fragment 1 1 w 0 10-sample w M10*fragment 1 1 w 0 9)
      -wedge w B9 B10*fragment 1 1 w 0 5
      -wedge w D9 D10*(fragment 1 1 w 0 6+2*w 0*fragment 1 1 w 0 4))

theorem observation_map (φ : K →+* F) (w : Fin 11 → K) :
    φ (obstruction w)=obstruction (φ ∘ w) := by
  simp only [obstruction,wedge,map_add,map_sub,map_mul,map_ofNat,map_one,
    fragment_map,sample_map,Function.comp_apply]

theorem first_two (w : Fin 11 → K) :
    fragment 1 1 w 1 2=0 ∧ fragment 1 1 w 1 3=0 := by
  have h2 : onlyCodes 1 2=[] := by decide +kernel
  have h3 : onlyCodes 1 3=[] := by decide +kernel
  rw [fragment_plain,fragment_plain,part_codes,part_codes,h2,h3]
  exact ⟨rfl,rfl⟩

theorem cancel_columns (w : Fin 11 → K) (hw : w 8=1) (c : K)
    (eq : ∀ j,fragment 1 1 w 0 j+c*fragment 1 1 w 1 j=0) :
    obstruction w=0 := by
  have e2 := eq 2
  have e3 := eq 3
  have e4 := eq 4
  have e5 := eq 5
  have e6 := eq 6
  rw [(first_two w).1,mul_zero,add_zero] at e2
  rw [(first_two w).2,mul_zero,add_zero] at e3
  rw [coeff41 w hw] at e4
  rw [coeff51 w hw] at e5
  rw [coeff61 w hw] at e6
  have e9 := split9 w hw
  have e10 := split10 w hw
  rw [e2,add_zero] at e9
  rw [e3,add_zero] at e10
  have row9 := eq 9
  have row10 := eq 10
  rw [e9] at row9
  rw [e10] at row10
  unfold obstruction wedge
  linear_combination
    3240*w 0*w 1*(sample w M9*row10-sample w M10*row9)+
    (sample w M9*sample w X10-sample w M10*sample w X9)*e4-
    20*w 0*w 1*((sample w M9*sample w B10-sample w M10*sample w B9)*e5+
      (sample w M9*sample w D10-sample w M10*sample w D9)*(e6+2*w 0*e4))

open IsLocalRing
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation E Γ} {z : Fin 11 → E} {R S : E}

theorem project (p : Chart V false false R S z) (hu : V (z 7)≤1) (hc : 1<V (z 8)) :
    obstruction (picture V z)=0 := by
  have hr : R=1 := p.r
  have hs : S=1 := p.t
  subst R S
  have hz := cancel_columns (affinePoint z)
    (c_unit ((map_ne_zero V).mp (zero_lt_one.trans hc).ne')) (z 8) (p.affine hc)
  let A := V.valuationSubring
  let w : Fin 11 → A := fun i => ⟨affinePoint z i,p.integral hu hc i⟩
  have l : obstruction w=0 := by
    apply A.subtype_injective
    rw [observation_map,map_zero]
    exact hz
  have f : picture V z=residue A ∘ w := by
    rw [picture_finite hu hc]
    exact funext fun i => ground_lift V (w i)
  rw [f,←observation_map,l,map_zero]

#print axioms observation_map
#print axioms first_two
#print axioms cancel_columns
#print axioms project
end
end MultiplicationBudget.BReflection.Balanced.Away
