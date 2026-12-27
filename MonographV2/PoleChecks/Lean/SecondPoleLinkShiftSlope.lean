import SecondPoleLinkPeakDispTerms

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 28000

variable {R S : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

def dispSlope (Y : R[X]) (w : RowInput R) (e : R) :=
  let T := finiteLowT Y w e
  let V := vOf Y T
  (shiftR1 (Y/ₘT) V (wbar V (wOf Y T))).coeff 5

theorem disp_slope_map (φ : R→+*S) {Y : R[X]} (hy : Centered Y 32)
    (w : RowInput R) (e : R) :
    φ (dispSlope Y w e)=dispSlope (Y.map φ) (mapRowInput φ w) (φ e) := by
  let T := finiteLowT Y w e
  let V := vOf Y T
  let W := wOf Y T
  have ht : Centered T 12 := finiteLowT_center Y w e
  have hv : Centered V 8 := v_top hy ht
  have hu : (wbar V W).map φ=wbar (V.map φ) (W.map φ) := by
    simp only [wbar,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Polynomial.map_sub,coeff_map,map_sub]
  change φ (((wbar V W*((Y/ₘT)/ₘV))%ₘV).coeff 5)=_
  rw [←coeff_map,map_modByMonic φ hv.monic,Polynomial.map_mul,hu,map_divByMonic φ hv.monic,
    map_divByMonic φ ht.monic]
  unfold V W
  rw [actual_v_map φ ht,actual_w_map φ hy ht]
  unfold T
  rw [finiteLowT_map φ hy]
  rfl

theorem disp_slope_good (g : Grade R) (rat0 : ∀ q : ℚ, g.pure 0 (algebraMap ℚ R q))
    {Y : R[X]} (hy : Centered Y 32) (hY : g.Good Y)
    (w : RowInput R) (e : R) (ha : g.pure 10 w.a) (hb : g.pure 9 w.b)
    (hd : g.pure 8 w.d) (hf : g.pure 6 w.f) (hg : g.pure 5 w.g)
    (he : g.pure 3 e) : g.pure 5 (dispSlope Y w e) := by
  have ht : g.Good (finiteLowT Y w e) := by
    unfold finiteLowT
    apply g.good_add (finite_high_section_zero_good g rat0 hy hY {w with x:=0} ha hb hd hf hg rfl)
    apply g.mono
    unfold half
    exact g.neg (g.mul (rat0 (1/2)) he)
  obtain ⟨hv,_,hw,_⟩ := finite_high_graded_div g hy (finiteLowT_center Y w e) hY ht
  exact (pure_reciprocal_pair g hy (finiteLowT_center Y w e) hY ht hv hw).2.1 5

#print axioms dispSlope
#print axioms disp_slope_map
#print axioms disp_slope_good

local instance localDispSlope (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [Field E] [Algebra ℚ E]

theorem disp_slope_value (y : Fin 31→E) (u : Fin 10→E) (hu : u 9=0) :
    let x := biChartAssignment y u 0 0
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let p := dispSlope Y (finiteLowRowJet u) (finiteJetMonomial 3 (u 9))
    finiteScalePick 5 p=evalR 41 x chartPacked044Value681 := by
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let w := finiteLowRowJet u
  have hy : Centered Y 32 := NormalB.target_top _
  have hx : w.x=0 := rfl
  have h9 : finiteJetMonomial 3 (u 9)=(0:DualNumber (DualNumber E)) := by rw [hu];rfl
  have h0 : finiteJetMonomial 0 (0:E)=(0:DualNumber (DualNumber E)) := rfl
  have hJ := (jet_divided_assignment y u 0 0).2.1
  have h := (jet_division_identity hy w 0).2.1
  change (jetDivided Y w w.x 0).2.1=(jetOffset Y w).coeff 5+0*w.g at h
  rw [zero_mul,add_zero,hx] at h
  have h' : (jetOffset Y w).coeff 5=dispSlope Y w (finiteJetMonomial 3 (u 9)) := by
    simp only [jetOffset,hx,h9,dispSlope,finiteLowT,half,mul_zero,neg_zero,map_zero,
      zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0)]
  change finiteScalePick 1 ((jetDivided Y w (finiteJetMonomial 0 0) (finiteJetMonomial 0 0)).2.1)=_ at hJ
  rw [h0,h,h'] at hJ
  exact hJ

#print axioms disp_slope_value
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftSlope1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftSlope2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftSlope3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftSlope4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftSlope5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftSlope6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftSlope7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftSlope8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftSlope9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondDispSlope :=
  dispSlope secondOriginalDualTarget secondDispInput secondDispEta

def secondDispSlopeJet (q : SecondActualPrime) (A B : PencilSource) :=
  let y := secondDispY q A B
  let w := secondDispW q A B
  dispSlope (NormalB.target (fun j=>finiteJetMonomial j.val (y j)))
    (finiteLowRowJet w) (finiteJetMonomial 3 (w 9))

theorem disp_slope_realization {I E : Type} [CommRing I] [IsDomain I] [Algebra ℚ I]
    [Field E] [Algebra ℚ E] (ι : I→+*PencilSource) (ρ : I→+*E) (A B : PencilSource)
    (y : Fin 31→I) (u : Fin 10→I) (s : Fin 31→E) (t : Fin 10→E)
    (hy : ρ ∘ y=s) (hu : ρ ∘ u=t)
    (hY : (NormalB.target (fun k=>finiteScaleMonomial k.val (y k))).map
      (finiteDualScaleMap (eval₂RingHom ι A) B)=secondOriginalDualTarget)
    (hX : mapRowInput (finiteDualScaleMap (eval₂RingHom ι A) B)
      (finiteLowRowMonomial u)=secondDispInput)
    (hE : finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial 3 (u 9))=secondDispEta) :
    ∃ z : DualNumber I[X],finiteScaleColor 5 z ∧
      finiteDualScaleMap (eval₂RingHom ι A) B z=secondDispSlope ∧
      finiteDualScaleMap (finiteScaleJet ρ) 1 z=dispSlope (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9)) := by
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
  have hg : g.pure 5 (dispSlope Y w e) :=
    disp_slope_good g hrat hc (finiteScaleTarget_good y) w e
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) (finiteScaleMonomial_good 3 (u 9))
  have hφ : φ (dispSlope Y w e)=secondDispSlope := by
    rw [disp_slope_map φ hc]
    change dispSlope (Y.map φ) (mapRowInput φ (finiteLowRowMonomial u))
      (φ (finiteScaleMonomial 3 (u 9)))=_
    change Y.map φ=secondOriginalDualTarget at hY
    rewrite [hY,hX,hE]
    rfl
  have hψ : ψ (dispSlope Y w e)=dispSlope (NormalB.target (fun k=>finiteJetMonomial k.val (s k)))
      (finiteLowRowJet t) (finiteJetMonomial 3 (t 9)) := by
    have hm := @disp_slope_map (DualNumber I[X]) (DualNumber (DualNumber E))
      (inferInstanceAs (CommRing (DualNumber I[X])))
      (inferInstanceAs (Nontrivial (DualNumber I[X])))
      (secondDualRatAlgebra I[X])
      (inferInstanceAs (CommRing (DualNumber (DualNumber E))))
      (secondDualRatAlgebra (DualNumber E)) ψ Y hc w e
    rw [hm]
    have ht : Y.map ψ=NormalB.target (fun k => finiteJetMonomial k.val ((ρ∘y) k)) :=
      finiteScaleTarget_jet ρ y
    have hw : mapRowInput ψ w=finiteLowRowJet (ρ∘u) := finiteLowRow_jet ρ u
    have he : ψ e=finiteJetMonomial 3 ((ρ∘u) 9) := finiteScaleMonomial_jet ρ _ _
    rw [ht,hw,he,hy,hu]
  exact ⟨_,hg,hφ,hψ⟩

#print axioms disp_slope_realization

/-- The fifth coefficient of the derivative remains visible after division by B. -/
theorem second_disp_slope (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B) :
    DispProjected q A B 5 secondDispSlope
      (finiteScalePick 5 (secondDispSlopeJet q A B)) := by
  let I := secondDVR q
  let _ : Algebra ℚ I := ((ground (F:=L 31) (secondIdeal q)).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue I
  obtain ⟨a,y,u,ha,hn,hz,hy,hu,hY,hX,hE⟩ := second_disp_lift q A B h
  obtain ⟨z,hg,hφ,hψ⟩ := disp_slope_realization ι ρ A B y u (secondDispY q A B) (secondDispW q A B)
    hy hu hY hX hE
  have hzp := second_disp_project q A B h.hb0 a ha hn hz 5 z hg
  dsimp only at hzp
  rw [hφ,hψ] at hzp
  exact hzp


theorem SecondShiftBand.slope_residue {q : SecondActualPrime} (w : SecondShiftBand q) :
    takeResidue (primeToField (secondIdeal q)) (secondDispSlope.snd/ratio29)=
      dispValue (secondDispArgs q) MF25.ReflectionSixthPacket.RatJet.chartPacked044Value681 := by
  have h := second_disp_slope q secondDispScale ratio29 w.bounds
  rw [←w.match_values]
  exact h.2.trans (disp_slope_value _ _ (second_disp_w9 q secondDispScale ratio29 w.bounds))

#print axioms SecondShiftBand.slope_residue
#print axioms secondDispSlope
#print axioms secondDispSlopeJet
#print axioms second_disp_slope

end
end MultiplicationBudget.BReflection.Semilinear
