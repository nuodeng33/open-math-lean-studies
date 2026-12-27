import FirstPoleBaseChange
import FirstPoleRational
import FirstPolePacket

/-! Evaluate both reflection sums with physical coordinates. In the
first pencil the sixth packet and the residual set are disjoint. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare MultiplicationBudget.StagesB
open scoped Classical
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 10000

variable {Ω Γ : Type} [Field Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)
    (c : Level) (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
    (fixed : ∀ j, polynomialSign P31 (f j) = f j)

def numberOfPoles : ℕ :=
  let := pencilAlgebra f hf
  Nat.card {σ : PencilSource →ₐ[PencilField] Ω // ¬∀ j, ν (σ (physical c j)) ≤ 1}

abbrev BasePlaces (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f)) :=
  let := pencilBaseAlgebra f hf
  (zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource)

def retainedWeight (i : Fintype (BasePlaces f hf)) : ℕ :=
  let := pencilBaseAlgebra f hf
  let := i
  let α := polynomialSign (L 31)
  let σ := fractionSign P31
  let comm := actual_base_commutes f hf fixed
  let inv := fractionSign_involutive P31
  let p := zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  let g := restrictInvolution α σ comm inv
  let hg := restrict_commutes α σ comm inv
  let test := fun q : BasePlaces f hf =>
    (∃ h : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q h = 1) ∧
     ¬∀ j, regular q.val (physical c j)
  ∑ q ∈ Finset.univ.filter test,
    q.val.ramificationIdx PencilBase * q.val.inertiaDeg PencilBase

variable [IsAlgClosed Ω] {ν} (hc : CenteredAtZero ν)
include hc in
theorem coordinate_parity (i : Fintype (BasePlaces f hf)) :
    numberOfPoles ν c f hf % 2 = retainedWeight c f hf fixed i % 2 := by
  let alg : Algebra PencilField PencilSource := pencilAlgebra f hf
  let base : Algebra PencilBase PencilSource := pencilBaseAlgebra f hf
  have ht := pencilTower f hf
  have hf' := actualPencilFinite f hf
  have : CharZero PencilField := inferInstance
  have : Algebra.IsSeparable PencilField PencilSource := inferInstance
  let : Fintype ((zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource)) := i
  have hb : ∀ a : PencilBase,
      ν (algebraMap PencilField Ω (algebraMap PencilBase PencilField a)) ≤ 1 := hc.bound
  have hr : ∀ a : PencilBase, a ∈ zeroPrime (L 31) ↔
      ν (algebraMap PencilField Ω (algebraMap PencilBase PencilField a)) < 1 := hc.center
  have result := over_base (A:=PencilBase) PencilField PencilSource Ω ν hb
    (polynomialSign (L 31)) (fractionSign P31) (actual_base_commutes f hf fixed)
    (fractionSign_involutive P31) (zeroPrime (L 31))
    (polynomialSign_baseResidueFixed (L 31)) (zeroPrime_ne_bot (L 31))
    hr (physical c) (physical_sign c)
  unfold numberOfPoles retainedWeight
  dsimp only at result ⊢
  refine result.trans ?_
  refine congrArg (fun n : ℕ => n%2) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext q
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

variable [CharZero Ω]
include hc in
theorem first_pencil_partition (i : Fintype (BasePlaces familyOne familyOne_injective)) :
    retainedWeight src₁ familyOne familyOne_injective (family₁_sign_fixed _) i % 2 =
      (Nat.card (PacketSolutions ν) + Nat.card (Residual ν)) % 2 := by
  refine (coordinate_parity src₁ familyOne familyOne_injective
    (family₁_sign_fixed _) hc i).symm.trans ?_
  exact congrArg (fun r : ℕ => r%2) (geometric_partition hc)

#print axioms coordinate_parity
#print axioms first_pencil_partition
end
end MultiplicationBudget.BReflection.GeometricMass
