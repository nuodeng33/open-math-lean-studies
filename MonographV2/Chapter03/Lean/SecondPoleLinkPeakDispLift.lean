import SecondPoleLinkShiftProject
import SecondFiniteLowProgram
import SecondPoleLinkShiftExpr
import SecondPoleLinkShiftCuts

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 28000

variable {D K E : Type} [CommRing D] [Field K] [CommRing E]

/-- Recover the normalized scalar, together with the residue of the
correct coefficient, in all four congruence classes. -/
theorem disp_pick (ι : D→+*K) (hi : Function.Injective ι) (ρ : D→+*E)
    (a : D) (ha : a≠0) (hρ : ρ a=0) (b : K) (hb : b≠0)
    (j : ℕ) (z : DualNumber D[X]) (hz : finiteScaleColor j z) :
    ∃ v : D, ι v=dispCoord (ι a) b j (finiteDualScaleMap (eval₂RingHom ι (ι a)) b z) ∧
      ρ v=finiteScalePick j (finiteDualScaleMap (finiteScaleJet ρ) 1 z) := by
  have hh : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hh with h|h|h|h <;> simp only [dispCoord,finiteScalePick,finiteScaleColor,h] at hz ⊢
  · refine ⟨z.fst.eval a,?_,?_⟩
    · change ι (z.fst.eval a)=z.fst.eval₂ ι (ι a)
      rw [eval₂_at_apply]
    change ρ (z.fst.eval a)=ρ (z.fst.coeff 0)
    rw [←eval_map_apply,hρ,←coeff_zero_eq_eval_zero,coeff_map]
  · refine ⟨z.snd.eval a,?_,?_⟩
    · change ι (z.snd.eval a)=b*z.snd.eval₂ ι (ι a)/b
      rw [eval₂_at_apply,mul_div_cancel_left₀ _ hb]
    change ρ (z.snd.eval a)=(1*finiteScaleJet ρ z.snd).fst
    rw [one_mul]
    change ρ (z.snd.eval a)=ρ (z.snd.coeff 0)
    rw [←eval_map_apply,hρ,←coeff_zero_eq_eval_zero,coeff_map]
  · obtain ⟨p,hp⟩ := hz.2
    have hia : ι a≠0 := fun h=>ha (hi (h.trans (map_zero ι).symm))
    refine ⟨p.eval a,?_,?_⟩
    · change ι (p.eval a)=z.fst.eval₂ ι (ι a)/ι a
      rw [hp,eval₂_mul,eval₂_X,eval₂_at_apply,mul_div_cancel_left₀ _ hia]
    change ρ (p.eval a)=ρ (z.fst.coeff 1)
    rw [hp,coeff_X_mul,←eval_map_apply,hρ,←coeff_zero_eq_eval_zero,coeff_map]
  have hh : finiteScaleColor 3 z := by
    simp only [finiteScaleColor,show 3%4=3 by decide]
    exact hz
  obtain ⟨v,hv,hr⟩ := finiteScaleJet_mixed_coordinate ι hi ρ a ha hρ b hb z hh
  exact ⟨v,hv.trans (div_div _ _ _).symm,hr⟩

#print axioms disp_pick
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftLift1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftLift2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftLift3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftLift4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftLift5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftLift6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftLift7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftLift8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftLift9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondDispInput : RowInput (DualNumber PencilSource) :=
  {secondOriginalDualRow with x:=0,u:=0,s:=0,r:=0}

def secondDispEta :=
  secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget secondDispInput)

def secondDispY (q : SecondActualPrime) (A B : PencilSource) (k : Fin 31) :=
  takeResidue (primeToField (secondIdeal q))
    (dispCoord A B k.val (secondDualTargetLabels secondOriginalTargetLabels k))

def secondDispW (q : SecondActualPrime) (A B : PencilSource) (k : Fin 10) :=
  takeResidue (primeToField (secondIdeal q)) (dispCoord A B (finiteLowFieldColor k)
    (finiteLowFieldValues secondDispInput secondDispEta k))

structure DispBounds (q : SecondActualPrime) (A B : PencilSource) : Prop where
  ha0 : A≠0
  hb0 : B≠0
  small : secondV q A<1
  param : secondV q trueParam≤secondV q A
  big : 1≤secondV q B
  a : secondV q secondOriginalEvenRow.a≤secondV q A
  b : secondV q secondOriginalOddRow.b≤secondV q B
  d : secondV q secondOriginalEvenRow.d≤1
  f : secondV q secondOriginalEvenRow.f≤secondV q A
  g : secondV q secondOriginalOddRow.g≤secondV q B
  t : secondV q secondOriginalEvenRow.t≤1
  c : secondV q secondOriginalEvenRow.c≤1
  e0 : secondDispEta.fst=0
  e : secondV q secondDispEta.snd<secondV q A*secondV q B

theorem disp_monomial_target {I : Type} [CommRing I] (ι : I→+*PencilSource)
    (A B : PencilSource) (y : Fin 31→I)
    (hy : ∀ k : Fin 31,finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial k.val (y k))=
      secondDualTargetLabels secondOriginalTargetLabels k) :
    (NormalB.target (fun k => finiteScaleMonomial k.val (y k))).map
      (finiteDualScaleMap (eval₂RingHom ι A) B)=secondOriginalDualTarget := by
  unfold secondOriginalDualTarget
  rw [NormalB.target_map]
  exact congrArg NormalB.target (funext hy)

#print axioms disp_monomial_target

theorem second_disp_lift (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B) :
    let ι := primeToField (secondIdeal q)
    let ρ := IsLocalRing.residue (secondDVR q)
    let φ := finiteDualScaleMap (eval₂RingHom ι A) B
    ∃ a : secondDVR q, ∃ y : Fin 31→secondDVR q, ∃ u : Fin 10→secondDVR q,
      ι a=A ∧ a≠0 ∧ ρ a=0 ∧ ρ ∘ y=secondDispY q A B ∧ ρ ∘ u=secondDispW q A B ∧
      (NormalB.target (fun j => finiteScaleMonomial j.val (y j))).map φ=secondOriginalDualTarget ∧
      mapRowInput φ (finiteLowRowMonomial u)=secondDispInput ∧
      φ (finiteScaleMonomial 3 (u 9))=secondDispEta := by
  let V := secondV q
  let I := secondDVR q
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue I
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, ι a=x) ↔ V x≤1 := second_scalar_local_iff q
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let x := secondDispInput
  let e := secondDispEta
  let Y := secondOriginalDualTarget
  have hY := secondFinite_target_grade q A B h.small.le h.param h.big
  let G := secondFiniteValGrade V (V A) (V B) h.small.le
  obtain ⟨ha,hb,hd,hf,hg,_,ht,_,hc,_,_⟩ := second_original_colors
  have liftY (k : Fin 31) : ∃ y : I, ρ y=secondDispY q A B k ∧
      φ (finiteScaleMonomial k.val y)=secondDualTargetLabels secondOriginalTargetLabels k := by
    have hj := hY k.val
    change finiteValColor V (V A) (V B) k.val (Y.coeff k.val) at hj
    have h' : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,
        show ¬k.val=32 by omega,ite_false,zero_add]
    rw [h'] at hj
    obtain ⟨y,h₁,h₂⟩ := disp_lift V ι hv A B h.ha0 h.hb0 k.val _ hj
    refine ⟨y,?_,h₂⟩
    rw [secondDispY,←h₁,take_from ι hi]
  have liftU (k : Fin 10) : ∃ u : I, ρ u=secondDispW q A B k ∧
      φ (finiteScaleMonomial (finiteLowFieldColor k) u)=finiteLowFieldValues x e k := by
    have h' : G.pure (finiteLowFieldColor k) (finiteLowFieldValues x e k) := by
      fin_cases k
      · exact ⟨ha,h.a⟩
      · exact ⟨hb,h.b⟩
      · exact ⟨hd,h.d⟩
      · exact ⟨hf,h.f⟩
      · exact ⟨hg,h.g⟩
      · exact ⟨ht,h.t⟩
      · exact ⟨hc,h.c⟩
      · exact G.zero 2
      · exact G.zero 1
      exact ⟨h.e0,h.e.le⟩
    obtain ⟨u,h₁,h₂⟩ := disp_lift V ι hv A B h.ha0 h.hb0 (finiteLowFieldColor k)
      (finiteLowFieldValues x e k) h'
    refine ⟨u,?_,h₂⟩
    change ρ u=takeResidue ι (dispCoord A B (finiteLowFieldColor k) (finiteLowFieldValues x e k))
    rw [←h₁,take_from ι hi]
  choose y h₁ h₂ using liftY
  choose u h₃ h₄ using liftU
  obtain ⟨a,ha'⟩ := (hv A).mpr h.small.le
  have hn : a≠0 := fun he=>h.ha0 (by rw [←ha',he,map_zero])
  have hz : ρ a=0 := strict_zero V ι hi hv _ (by rw [ha'];exact h.small)
  refine ⟨a,y,u,ha',hn,hz,funext h₁,funext h₃,?_,?_,h₄ 9⟩
  · exact disp_monomial_target ι A B y h₂
  exact finiteLowRow_actual_map φ x e u h₄

#print axioms secondDispInput
#print axioms secondDispEta
#print axioms secondDispY
#print axioms secondDispW
#print axioms DispBounds
#print axioms second_disp_lift

end
end MultiplicationBudget.BReflection.Semilinear
