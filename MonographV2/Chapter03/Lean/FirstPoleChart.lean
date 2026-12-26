import FirstPoleFiber
import SixthPacketCenter
import BRowNaturalFiber

/-! The actual quotient rows and the coefficient P₁₁ commute with any
field embedding. The polynomials are divided by their monic factors
before the change of field. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare BRowBridge MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 830000
set_option maxRecDepth 23000
variable {E K : Type} [Field E] [Field K]

def sendRaw (i : E →+* K) (x : Raw E) : Raw K :=
  ⟨i x.a,i x.b,i x.d,i x.F,i x.G,i x.alpha,i x.t,i x.u,i x.c,i x.s,i x.r,i x.P⟩

variable [CharZero E] [CharZero K]
theorem attach_map (i : E →+* K) (Y : E[X]) (hy : OrderedB.Centered Y 32)
    (w : RowInput E) :
    sendRaw i (attach Y w) = attach (Y.map i) (mapInput (rat i) w) := by
  let φ := rat i
  have h := p_map φ (Y:=Y) (section_center Y w)
  rw [sectionT_map φ hy] at h
  have e := congrArg (fun p : K[X] => p.coeff 11) h
  change ((pOf Y (sectionT Y w)).map φ.toRingHom).coeff 11 = _ at e
  rw [coeff_map] at e
  apply Raw.ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  exact e

def originalRows (z : AffineB.Labels E) := attach (AffineB.F z) (origInput z)

theorem originalRows_map (i : E →+* K) (z : AffineB.Labels E) :
    sendRaw i (originalRows z) = originalRows (i ∘ z) := by
  have he := extract_map_on_fiber (rat i) (AffineB.F_top z) z rfl
  change mapInput (rat i) (origInput z) = extract ((AffineB.F z).map i) (i ∘ z) at he
  rw [originalRows,attach_map i _ (AffineB.F_top z),he,AffineB.map_F]
  rfl

theorem actual_extract {y : AffineB.Labels E} (x : AffineB.Fiber y) :
    originalRows x.val = attach (NormalB.target y) ((solutionEquiv y) x).val := by
  unfold originalRows origInput
  rw [x.property]
  rfl

def sourceRows : Raw PencilSource := originalRows (physical src₁)
def sourceLabel : PencilSource :=
  scale dst₁ trueParam (trueLabels familyOne familyOne_injective) 29

variable {Ω : Type} [Field Ω] [Algebra PencilField Ω] (σ : FirstEmb Ω)

theorem label_image : σ sourceLabel = target Ω dst₁ 29 := by
  let := pencilAlgebra familyOne familyOne_injective
  unfold sourceLabel target scale
  rw [map_mul,map_pow,on_parameter Ω familyOne familyOne_injective,
    on_constants Ω familyOne familyOne_injective]

def firstMap : PencilSource →+* Ω := by
  let := pencilAlgebra familyOne familyOne_injective
  exact σ.toRingHom

theorem rows_image [CharZero Ω] :
    sendRaw (firstMap σ) sourceRows =
      attach (NormalB.target (target Ω dst₁)) ((solutionEquiv _ ) (original Ω σ)).val := by
  rw [←actual_extract]
  exact originalRows_map (firstMap σ) (physical src₁)

#print axioms attach_map
#print axioms originalRows_map
#print axioms label_image
#print axioms rows_image
end
end MultiplicationBudget.BReflection.GeometricMass
