import FirstPolePhysical
import FirstPoleCoordinates
import FirstPoleUnit

/-! Identify the packet weight in the original prime spectrum, separately
from the rest of the escaping conjugates. All tests are in the same
function field and are independent of the choice of the cubic root. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal Semilinear MF25.BGenericSquare StagesB
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

abbrev FirstPlaces := BasePlaces familyOne familyOne_injective

def packetAt (q : FirstPlaces) : Prop :=
  let := pencilBaseAlgebra familyOne familyOne_injective
  entryTest (inMaximal PencilSource (zeroPrime (L 31)) q) sourceLabel sourceRows

def firstWeight (S : FirstPlaces → Prop) (i : Fintype FirstPlaces) : ℕ :=
  let := pencilBaseAlgebra familyOne familyOne_injective
  let := i
  ∑ q ∈ Finset.univ.filter S, q.val.ramificationIdx PencilBase * q.val.inertiaDeg PencilBase

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ} (hc : CenteredAtZero ν)

omit [CharZero Ω] in
include hc in
theorem first_count_by_place (U : FirstEmb Ω → Prop) (S : FirstPlaces → Prop)
    (i : Fintype FirstPlaces)
    (hh : let := pencilBaseAlgebra familyOne familyOne_injective
          ∀ (σ : FirstEmb Ω) (q : FirstPlaces),
            (∀ x : PencilSource, ν (σ x) ≤ 1 ↔ regular q.val x) → (U σ ↔ S q)) :
    Nat.card {σ : FirstEmb Ω // U σ} = firstWeight S i := by
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  have := pencilTower familyOne familyOne_injective
  have := actualPencilFinite familyOne familyOne_injective
  have : CharZero PencilField := inferInstance
  have : Algebra.IsSeparable PencilField PencilSource := inferInstance
  let : Fintype ((zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource)) := i
  have hb : ∀ a : PencilBase,
      ν (algebraMap PencilField Ω (algebraMap PencilBase PencilField a)) ≤ 1 := hc.bound
  have hr : ∀ a : PencilBase, a ∈ zeroPrime (L 31) ↔
      ν (algebraMap PencilField Ω (algebraMap PencilBase PencilField a)) < 1 := hc.center
  have count := selected_base PencilField PencilSource Ω ν hb (zeroPrime (L 31)) hr
    (zeroPrime_ne_bot (L 31)) U S hh
  exact count

include hc in
theorem packet_weight (i : Fintype FirstPlaces) :
    Nat.card (PacketSolutions ν) = firstWeight packetAt i := by
  rw [packet_emb_count]
  apply first_count_by_place hc _ _ i
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  dsimp only
  intro σ q hq
  have h : (fun x : PencilSource => ν (σ x) < 1) =
      inMaximal PencilSource (zeroPrime (L 31)) q := by
    funext x
    exact propext (small_iff PencilField PencilSource Ω ν (zeroPrime (L 31)) σ q hq x)
  rw [h]
  rfl

include hc in
theorem normalized_weight (i : Fintype FirstPlaces) :
    Nat.card (NormalizedPacket ν) = firstWeight packetAt i * 3 := by
  rw [normalized_triple,packet_weight hc i]

#print axioms first_count_by_place
#print axioms packet_weight
#print axioms normalized_weight
end
end MultiplicationBudget.BReflection.GeometricMass
