import SecondPoleLinkPeakDirectionRates
import BReflection.AdicPriority
import BReflection.WeightedOriginalResidue

/- The extra root fixes one and only one weighted pivot. Three ratios are
still values in the original number field, so its nonsquare tests survive. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]

def avoids (V : Valuation E Γ) (x : E) (c : ℤ) :=
  ∀ u : V.valuationSubring, (u:E)=x → ∀ m b : ℤ,
    ((m:ResidueField V.valuationSubring)*residue V.valuationSubring u+b)^2≠c

theorem inherited {K Δ : Type} [Field K] [Algebra K E]
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation K Δ) (V : Valuation E Γ)
    [v.HasExtension V] (x : K) (c : ℤ) (hc : ¬IsSquare (c:ResidueField v.valuationSubring)) :
    avoids V (algebraMap K E x) c := by
  intro u hu m b
  let t : v.valuationSubring := ⟨x,(Valuation.HasExtension.val_map_le_one_iff v V x).mp
    (by rw [←hu];exact u.property)⟩
  have k : algebraMap v.valuationSubring V.valuationSubring t=u := Subtype.ext hu.symm
  have h := original_residue_nonsquare_reflect v V _ hc
    ((m:ResidueField v.valuationSubring)*residue _ t+b)
  rw [map_add,map_mul,map_intCast,map_intCast,map_intCast,
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v V,k] at h
  exact h

structure Tests (V : Valuation E Γ) (aa d ratio : E) : Prop where
  discriminant : avoids V (d/aa) (-231)
  three : avoids V (aa/d) 3
  six : avoids V ratio 6

theorem tests_lift {K Δ : Type} [Field K] [Algebra K E]
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation K Δ) (V : Valuation E Γ)
    [v.HasExtension V] (x : Fin 11→K) (z : Fin 11→E) {ρ : E} (nz : ρ≠0)
    (h : ∀ i, algebraMap K E (x i)=ρ^(wt i)*z i)
    (h3 : ¬IsSquare (3:ResidueField v.valuationSubring))
    (h6 : ¬IsSquare (6:ResidueField v.valuationSubring))
    (hd : ¬IsSquare (-231:ResidueField v.valuationSubring)) :
    Tests V (ρ⁻¹^2) (z 0) (z 2/(ρ⁻¹*z 1)) := by
  have d : algebraMap K E (x 0)=z 0/(ρ⁻¹^2) := by
    rw [h,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  have b : algebraMap K E (x 0)⁻¹=(ρ⁻¹^2)/z 0 := by rw [map_inv₀,d,inv_div]
  have a : algebraMap K E (x 2/x 1)=z 2/(ρ⁻¹*z 1) := by
    rw [map_div₀,h,h]
    change ρ^3*z 2/(ρ^2*z 1)=_
    rw [show ρ^2*z 1=ρ^3*(ρ⁻¹*z 1) by field_simp]
    exact mul_div_mul_left _ _ (pow_ne_zero 3 nz)
  refine ⟨?_,?_,?_⟩
  · rw [←d]
    exact inherited v V _ _ (by simpa using hd)
  · rw [←b]
    exact inherited v V _ _ (by simpa using h3)
  rw [←a]
  exact inherited v V _ _ (by simpa using h6)

def bandWeights : Fin 6→ℕ := ![1,3,5,2,2,4]
def band (a : E) (z : Fin 11→E) : Fin 6→E := ![a,z 2,z 5,z 0,z 1,z 3]

structure Physical (V : Valuation E Γ) (a : E) (z : Fin 11→E) (k : Fin 6) : Prop where
  nz : a≠0
  live : z 7≠0 ∨ z 8≠0 ∨ z 9≠0
  eq : ∀ i,liftRow a 1 z i=0
  bound : ∀ i,V (band a z i)≤1
  one : band a z k=1
  small : ∀ i,i<k → V (band a z i)<1
  tests : Tests V (a^2) (z 0) (z 2/(a*z 1))

inductive Place : Prop where
 | atRoot {E Γ : Type} [Field E] [CharZero E] [LinearOrderedCommGroupWithZero Γ]
     (V : Valuation E Γ) (hc : CharP (ResidueField V.valuationSubring) 31)
     (a : E) (z : Fin 11→E) (k : Fin 6) (p : Physical V a z k) : Place

#print axioms avoids
#print axioms inherited
#print axioms tests_lift
#print axioms bandWeights
#print axioms band

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
