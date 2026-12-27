import SecondPoleLinkPeakDispLift

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftLow1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftLow2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftLow3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftLow4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftLow5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftLow6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftLow7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftLow8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftLow9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def DispProjected (q : SecondActualPrime) (A B : PencilSource) (j : ℕ)
    (z : DualNumber PencilSource) (x : secondK q) : Prop :=
  secondV q (dispCoord A B j z)≤1 ∧
  takeResidue (primeToField (secondIdeal q)) (dispCoord A B j z)=x

theorem second_disp_project (q : SecondActualPrime) (A B : PencilSource) (hb : B≠0)
    (a : secondDVR q) (ha : primeToField (secondIdeal q) a=A)
    (hne : a≠0) (hz : IsLocalRing.residue (secondDVR q) a=0) (j : ℕ)
    (z : DualNumber (secondDVR q)[X]) (h : finiteScaleColor j z) :
    let ι := primeToField (secondIdeal q)
    let ρ := IsLocalRing.residue (secondDVR q)
    let φ := finiteDualScaleMap (eval₂RingHom ι A) B
    let ψ := finiteDualScaleMap (finiteScaleJet ρ) 1
    DispProjected q A B j (φ z) (finiteScalePick j (ψ z)) := by
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  have hi := primeToField_injective (secondIdeal q)
  obtain ⟨u,hu,hr⟩ := disp_pick ι hi ρ a hne hz B hb j z h
  rw [ha] at hu
  dsimp only
  refine ⟨(second_scalar_local_iff q _).mp ⟨u,hu⟩,?_⟩
  rw [←hu,take_from ι hi]
  exact hr

def secondDispLow :=
  finiteLowProgram secondOriginalDualTarget secondDispInput secondDispEta

def secondDispLowJet (q : SecondActualPrime) (A B : PencilSource) :=
  let y := secondDispY q A B
  let w := secondDispW q A B
  finiteLowProgram (NormalB.target (fun j=>finiteJetMonomial j.val (y j)))
    (finiteLowRowJet w) (finiteJetMonomial 3 (w 9))

theorem disp_low_realization {I E : Type} [CommRing I] [IsDomain I] [Algebra ℚ I]
    [Field E] [Algebra ℚ E] (ι : I→+*PencilSource) (ρ : I→+*E) (A B : PencilSource)
    (y : Fin 31→I) (u : Fin 10→I) (s : Fin 31→E) (t : Fin 10→E) (j : ℕ)
    (hy : ρ ∘ y=s) (hu : ρ ∘ u=t)
    (hY : (NormalB.target (fun k=>finiteScaleMonomial k.val (y k))).map
      (finiteDualScaleMap (eval₂RingHom ι A) B)=secondOriginalDualTarget)
    (hX : mapRowInput (finiteDualScaleMap (eval₂RingHom ι A) B)
      (finiteLowRowMonomial u)=secondDispInput)
    (hE : finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial 3 (u 9))=secondDispEta) :
    ∃ z : DualNumber I[X],finiteScaleColor j z ∧
      finiteDualScaleMap (eval₂RingHom ι A) B z=secondDispLow.coeff j ∧
      finiteDualScaleMap (finiteScaleJet ρ) 1 z=(finiteLowProgram (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9))).coeff j := by
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let ψ := finiteDualScaleMap (finiteScaleJet ρ) 1
  let Y := NormalB.target (fun j => finiteScaleMonomial j.val (y j))
  let w := finiteLowRowMonomial u
  let e := finiteScaleMonomial 3 (u 9)
  let g := finiteScaleGrade (D:=I)
  have hc : Centered Y 32 := NormalB.target_top _
  have hrat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber I[X]) c) := by
    change (0:I[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have hg : g.Good (finiteLowProgram Y w e) :=
    finiteLowProgram_good g hrat hc (finiteScaleTarget_good y) w e
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) (finiteScaleMonomial_good 3 (u 9))
      (finiteScaleMonomial_good 0 (u 5)) (finiteScaleMonomial_good 0 (u 6))
      (finiteScaleMonomial_good 2 (u 7)) (finiteScaleMonomial_good 1 (u 8))
  have hφ : φ ((finiteLowProgram Y w e).coeff j)=secondDispLow.coeff j := by
    rw [←coeff_map,finiteLowProgram_map φ hc]
    change (finiteLowProgram (Y.map φ) (mapRowInput φ (finiteLowRowMonomial u))
      (φ (finiteScaleMonomial 3 (u 9)))).coeff j=_
    change Y.map φ=secondOriginalDualTarget at hY
    rewrite [hY,hX,hE]
    rfl
  have hψ : ψ ((finiteLowProgram Y w e).coeff j)=(finiteLowProgram (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9))).coeff j := by
    have hm := @finiteLowProgram_map (DualNumber I[X]) (DualNumber (DualNumber E))
      (inferInstanceAs (CommRing (DualNumber I[X])))
      (inferInstanceAs (Nontrivial (DualNumber I[X])))
      (secondDualRatAlgebra I[X])
      (inferInstanceAs (CommRing (DualNumber (DualNumber E))))
      (secondDualRatAlgebra (DualNumber E)) ψ Y hc w e
    rw [←coeff_map,hm]
    have ht : Y.map ψ=NormalB.target (fun k => finiteJetMonomial k.val ((ρ∘y) k)) :=
      finiteScaleTarget_jet ρ y
    have hw : mapRowInput ψ w=finiteLowRowJet (ρ∘u) := finiteLowRow_jet ρ u
    have he : ψ e=finiteJetMonomial 3 ((ρ∘u) 9) := finiteScaleMonomial_jet ρ _ _
    rw [ht,hw,he,hy,hu]
  exact ⟨_,hg j,hφ,hψ⟩

#print axioms disp_low_realization

/-- Evaluate each bounded low slot with s and r set to zero.
The displacement corrections are recovered from the original equations. -/
theorem second_disp_low (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B)
    (j : ℕ) :
    DispProjected q A B j (secondDispLow.coeff j)
      (finiteScalePick j ((secondDispLowJet q A B).coeff j)) := by
  let I := secondDVR q
  let _ : Algebra ℚ I := ((ground (F:=L 31) (secondIdeal q)).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue I
  obtain ⟨a,y,u,ha,hn,hz,hy,hu,hY,hX,hE⟩ := second_disp_lift q A B h
  obtain ⟨z,hg,hφ,hψ⟩ := disp_low_realization ι ρ A B y u (secondDispY q A B) (secondDispW q A B) j
    hy hu hY hX hE
  have hzp := second_disp_project q A B h.hb0 a ha hn hz j z hg
  dsimp only at hzp
  rw [hφ,hψ] at hzp
  exact hzp

#print axioms DispProjected
#print axioms second_disp_project
#print axioms secondDispLow
#print axioms secondDispLowJet
#print axioms second_disp_low

end
end MultiplicationBudget.BReflection.Semilinear
