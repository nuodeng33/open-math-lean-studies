import SecondPoleLinkPeakDispLow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 28000

variable {R S : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Before evaluating the high slots, retain the genuine mixed input.
The eighth slot itself supplies the coefficient for the other cuts. -/
def dispHighAt (Y : R[X]) (w : RowInput R) (e : R) (j : ℕ) :=
  let T := finiteLowT Y w e
  let V := vOf Y T
  let P := pOf Y T
  if j=8 then P.coeff 8 else dispIntercept V P j

theorem disp_high_at_map (φ : R→+*S) {Y : R[X]} (hy : Centered Y 32)
    (w : RowInput R) (e : R) (j : ℕ) :
    φ (dispHighAt Y w e j)=dispHighAt (Y.map φ) (mapRowInput φ w) (φ e) j := by
  have ht := finiteLowT_center Y w e
  by_cases h : j=8
  · simp only [dispHighAt,h,ite_true,←coeff_map,actual_p_map φ ht,finiteLowT_map φ hy]
  simp only [dispHighAt,h,ite_false,dispIntercept,map_sub,map_mul,←coeff_map,
    actual_p_map φ ht,actual_v_map φ ht,finiteLowT_map φ hy]

theorem disp_high_at_good (g : Grade R) (rat0 : ∀ q : ℚ, g.pure 0 (algebraMap ℚ R q))
    {Y : R[X]} (hy : Centered Y 32) (hY : g.Good Y)
    (w : RowInput R) (e : R) (ha : g.pure 10 w.a) (hb : g.pure 9 w.b)
    (hd : g.pure 8 w.d) (hf : g.pure 6 w.f) (hg : g.pure 5 w.g)
    (he : g.pure 3 e) (j : ℕ) :
    g.pure j (dispHighAt Y w e j) := by
  have ht : g.Good (finiteLowT Y w e) := by
    unfold finiteLowT
    apply g.good_add (finite_high_section_zero_good g rat0 hy hY {w with x:=0} ha hb hd hf hg rfl)
    apply g.mono
    unfold half
    exact g.neg (g.mul (rat0 (1/2)) he)
  obtain ⟨hv,hp,_⟩ := finite_high_graded_div g hy (finiteLowT_center Y w e) hY ht
  by_cases h : j=8
  · subst j
    exact hp 8
  simp only [dispHighAt,h,ite_false,dispIntercept,sub_eq_add_neg]
  exact g.add (hp j) (g.neg (g.period (by omega) (g.mul (hv j) (hp 8))))

#print axioms dispHighAt
#print axioms disp_high_at_map
#print axioms disp_high_at_good
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftHigh1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftHigh2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftHigh3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftHigh4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftHigh5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftHigh6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftHigh7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftHigh8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftHigh9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondDispHigh :=
  dispHighAt secondOriginalDualTarget secondDispInput secondDispEta

def secondDispHighJet (q : SecondActualPrime) (A B : PencilSource) :=
  let y := secondDispY q A B
  let w := secondDispW q A B
  dispHighAt (NormalB.target (fun j=>finiteJetMonomial j.val (y j)))
    (finiteLowRowJet w) (finiteJetMonomial 3 (w 9))

theorem disp_high_realization {I E : Type} [CommRing I] [IsDomain I] [Algebra ℚ I]
    [Field E] [Algebra ℚ E] (ι : I→+*PencilSource) (ρ : I→+*E) (A B : PencilSource)
    (y : Fin 31→I) (u : Fin 10→I) (s : Fin 31→E) (t : Fin 10→E) (j : ℕ)
    (hy : ρ ∘ y=s) (hu : ρ ∘ u=t)
    (hY : (NormalB.target (fun k=>finiteScaleMonomial k.val (y k))).map
      (finiteDualScaleMap (eval₂RingHom ι A) B)=secondOriginalDualTarget)
    (hX : mapRowInput (finiteDualScaleMap (eval₂RingHom ι A) B)
      (finiteLowRowMonomial u)=secondDispInput)
    (hE : finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial 3 (u 9))=secondDispEta) :
    ∃ z : DualNumber I[X],finiteScaleColor j z ∧
      finiteDualScaleMap (eval₂RingHom ι A) B z=secondDispHigh j ∧
      finiteDualScaleMap (finiteScaleJet ρ) 1 z=dispHighAt (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9)) j := by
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
  have hg : g.pure j (dispHighAt Y w e j) :=
    disp_high_at_good g hrat hc (finiteScaleTarget_good y) w e
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) (finiteScaleMonomial_good 3 (u 9))
      j
  have hφ : φ (dispHighAt Y w e j)=secondDispHigh j := by
    rw [disp_high_at_map φ hc]
    change dispHighAt (Y.map φ) (mapRowInput φ (finiteLowRowMonomial u))
      (φ (finiteScaleMonomial 3 (u 9))) j=_
    change Y.map φ=secondOriginalDualTarget at hY
    rewrite [hY,hX,hE]
    rfl
  have hψ : ψ (dispHighAt Y w e j)=dispHighAt (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9)) j := by
    have hm := @disp_high_at_map (DualNumber I[X]) (DualNumber (DualNumber E))
      (inferInstanceAs (CommRing (DualNumber I[X])))
      (inferInstanceAs (Nontrivial (DualNumber I[X])))
      (secondDualRatAlgebra I[X])
      (inferInstanceAs (CommRing (DualNumber (DualNumber E))))
      (secondDualRatAlgebra (DualNumber E)) ψ Y hc w e j
    rw [hm]
    have ht : Y.map ψ=NormalB.target (fun k => finiteJetMonomial k.val ((ρ∘y) k)) :=
      finiteScaleTarget_jet ρ y
    have hw : mapRowInput ψ w=finiteLowRowJet (ρ∘u) := finiteLowRow_jet ρ u
    have he : ψ e=finiteJetMonomial 3 ((ρ∘u) 9) := finiteScaleMonomial_jet ρ _ _
    rw [ht,hw,he,hy,hu]
  exact ⟨_,hg,hφ,hψ⟩

#print axioms disp_high_realization

/-- Evaluate the eighth slot and the high intercepts in the same
physical lift, preserving the mixed correction before specializing. -/
theorem second_disp_high_at (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B)
    (j : ℕ) :
    DispProjected q A B j (secondDispHigh j)
      (finiteScalePick j (secondDispHighJet q A B j)) := by
  let I := secondDVR q
  let _ : Algebra ℚ I := ((ground (F:=L 31) (secondIdeal q)).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue I
  obtain ⟨a,y,u,ha,hn,hz,hy,hu,hY,hX,hE⟩ := second_disp_lift q A B h
  obtain ⟨z,hg,hφ,hψ⟩ := disp_high_realization ι ρ A B y u (secondDispY q A B) (secondDispW q A B) j
    hy hu hY hX hE
  have hzp := second_disp_project q A B h.hb0 a ha hn hz j z hg
  dsimp only at hzp
  rw [hφ,hψ] at hzp
  exact hzp

#print axioms secondDispHigh
#print axioms secondDispHighJet
#print axioms second_disp_high_at

end
end MultiplicationBudget.BReflection.Semilinear
