import FirstPeakWeights
import FirstPolePSigned

/-! At the fifth unit, the three potential resonances are detected in the original field. The normalized quantity of weight seven is not assumed to descend. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000
variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

def Separated (v : Valuation K Γ) (ρ : K) (w : RowInput K) : Prop :=
  v (w.t⁻¹*w.r)≠v ρ^3 ∧ v ((w.t⁻¹)^2*w.c)≠v ρ^3 ∧ v w.x⁻¹≠v ρ^3

theorem nonresonance (hs : supports v q σ) (hq : retainedAway q)
    (hn : ρ≠0) (g : v (inputAt (original K σ) ρ).g=1) :
    Separated v ρ (inputAt (original K σ) ρ) := by
  let w := inputAt (original K σ) ρ
  let φ := firstMap σ
  obtain ⟨_,_,_,_,G,a,t,c,_,r,_⟩ := source_signed
  have no (z : PencilSource) (e : fractionSign P31 z= -z) : v (φ z)≠1 := fun he =>
    (small_source hs hq e (show firstMap σ z=φ z from rfl) he.le).ne he
  have h1 : w.g=ρ^7*φ sourceRows.G := source_grade σ ρ 4
  have h2 : w.t=ρ^8*φ sourceRows.t := source_grade σ ρ 6
  have h3 : w.r=ρ^11*φ sourceRows.r := source_grade σ ρ 10
  have h4 : w.c=ρ^12*φ sourceRows.c := source_grade σ ρ 8
  have h5 : w.x=ρ^4*φ sourceRows.alpha := source_grade σ ρ 5
  have n := pow_ne_zero 3 (v.ne_zero_iff.mpr hn)
  have upper (p : K) (he : v p=v ρ^3) : v (w.g*p/ρ^3)=1 := by
    rw [map_div₀,map_pow,map_mul,he,show v w.g=1 from g,one_mul,div_self n]
  change v (w.t⁻¹*w.r)≠v ρ^3 ∧ v ((w.t⁻¹)^2*w.c)≠v ρ^3 ∧ v w.x⁻¹≠v ρ^3
  refine ⟨?_,?_,?_⟩
  · intro e
    apply no (sourceRows.t⁻¹*sourceRows.r) (by rw [map_mul,map_inv₀,t,r,mul_neg])
    have id : φ (sourceRows.t⁻¹*sourceRows.r)=w.t⁻¹*w.r/ρ^3 := by
      rw [map_mul,map_inv₀,h2,h3,mul_inv]
      field_simp
    rw [id,map_div₀,e,map_pow,div_self n]
  · intro e
    apply no (sourceRows.G*((sourceRows.t⁻¹)^2*sourceRows.c))
      (by rw [map_mul,map_mul,map_pow,map_inv₀,G,t,c,neg_mul])
    have id : φ (sourceRows.G*((sourceRows.t⁻¹)^2*sourceRows.c))=w.g*((w.t⁻¹)^2*w.c)/ρ^3 := by
      rw [map_mul,map_mul,map_pow,map_inv₀,h1,h2,h4,mul_inv,mul_pow]
      field_simp
    rw [id]
    exact upper _ e
  intro e
  apply no (sourceRows.G*sourceRows.alpha⁻¹) (by rw [map_mul,map_inv₀,G,a,neg_mul])
  have id : φ (sourceRows.G*sourceRows.alpha⁻¹)=w.g*w.x⁻¹/ρ^3 := by
    rw [map_mul,map_inv₀,h1,h5,mul_inv]
    field_simp
  rw [id]
  exact upper _ e

omit [CharZero K] [Algebra PencilField K] in
theorem separate_square {w : RowInput K} (h : Separated v ρ w) :
    max (v (w.t⁻¹*w.r)) (v ((w.t⁻¹)^2*w.c)) ^ 2 ≠ v ρ^6 ∧ v w.x⁻¹^2 ≠ v ρ^6 := by
  have lift {b : Γ} (e : b≠v ρ^3) : b^2≠v ρ^6 := by
    intro k
    apply e
    apply (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
    rw [k,←pow_mul]
  refine ⟨lift ?_,lift h.2.2⟩
  rcases le_total (v (w.t⁻¹*w.r)) (v ((w.t⁻¹)^2*w.c)) with hl|hl
  · rw [max_eq_right hl];exact h.2.1
  rw [max_eq_left hl];exact h.1

#print axioms nonresonance
#print axioms separate_square
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth
