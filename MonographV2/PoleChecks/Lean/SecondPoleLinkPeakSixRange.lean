import FirstPeakLayerCapture
import SecondPoleLinkGround
import SecondPoleLinkPeakMixedOrigin
import SecondPoleLinkPeakPacketEnd
import SecondPoleLinkPeakCount

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegRadical (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MvPolynomial

def regularRadical : FiniteLayer.Polys :=
  C (-144)*X 29^2*X 28+C 180*X 25*X 29

theorem regular_degree : degreeOf 28 regularRadical=1 := by
  have m : (C (-144)*X 29^2:FiniteLayer.Polys)≠0 :=
    mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ (X_ne_zero _))
  have n : degreeOf 28 (C (-144)*X 29^2*X 28:FiniteLayer.Polys)=1 := by
    rw [degreeOf_mul_eq m (X_ne_zero _),degreeOf_X_self,
      degreeOf_mul_eq (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ (X_ne_zero _)),
      degreeOf_C,degreeOf_X_pow_of_ne _ (by decide)]
  have mul {p q : FiniteLayer.Polys} (a : degreeOf 28 p=0) (b : degreeOf 28 q=0) :
      degreeOf 28 (p*q)=0 := Nat.eq_zero_of_le_zero
        ((degreeOf_mul_le _ _ _).trans (by rw [a,b];exact le_rfl))
  have k : degreeOf 28 (C 180*X 25*X 29:FiniteLayer.Polys)=0 :=
    mul (mul degreeOf_C (degreeOf_X_of_ne (by decide))) (degreeOf_X_of_ne (by decide))
  rw [regularRadical,degreeOf_add_eq_of_degreeOf_lt (k.trans_lt (by rw [n];decide)),n]

theorem regular_nosquare {E : Type} [Field E] [CharZero E] (y : Fin 31→E)
    (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (t : E) (h : (972*t^2+48*y 28)*y 29-60*y 25=0) : False := by
  apply FiniteLayer.odd_nonsquare y hy ho regularRadical regular_degree
  refine ⟨54*t*y 29,?_⟩
  simp only [regularRadical,map_add,map_mul,map_pow,aeval_X,aeval_C]
  norm_num
  linear_combination -3*y 29*h

#print axioms regularRadical
#print axioms regular_degree
#print axioms regular_nosquare
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakNonSquare1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakNonSquare2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakNonSquare3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakNonSquare4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakNonSquare5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakNonSquare6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakNonSquare7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakNonSquare8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakNonSquare9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_peak_regular_nosquare (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (t : PencilSource) (ht : secondV q t≤1)
    (hs : secondV q ((972*t^2+48*secondTrueY 28)*secondTrueY 29-60*secondTrueY 25)<1) :
    False := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let r := takeResidue i
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨hy,hdeg⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ (secondY q) at hy
  change secondInertia q=Module.finrank ↥(generated (secondY q)) (secondK q) at hdeg
  rw [hdeg] at ho
  have e (j : Fin 31) : ∃ a,i a=secondTrueY j :=
    (hv _).mpr (secondAdic_trueLabels_unit q j).le
  obtain ⟨a,ha⟩ := e 28
  obtain ⟨b,hb⟩ := e 29
  obtain ⟨c,hc⟩ := e 25
  obtain ⟨d,hd⟩ := (hv t).mpr ht
  have hu : v (i ((972*d^2+48*a)*b-60*c))<1 := by
    rw [map_sub,map_mul,map_add,map_mul,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat,
      ha,hb,hc,hd]
    exact hs
  have hz := strict_zero v i hi hv _ hu
  rw [map_sub,map_mul,map_add,map_mul,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat] at hz
  apply regular_nosquare _ hy ho (r t)
  rw [←second_residue_ground,←second_residue_ground,←second_residue_ground]
  unfold r
  rw [←ha,←hb,←hc,←hd,take_from i hi,take_from i hi,take_from i hi,take_from i hi]
  exact hz

#print axioms second_peak_regular_nosquare

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegStage (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
namespace JetFinite
open FiniteLayer
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {w : RowInput (DualNumber K)} {y : Fin 31→K} {ρ B : K}

def direction (y : Fin 31→K) (ρ B : K) :=
  (peakHalfLabels (ρ^2) B (secondDualTargetLabels y) 29).snd

structure RegularModel (A : ValuationSubring K) (y : Fin 31→K) (ρ B : K)
    (w : RowInput (DualNumber K)) : Prop where
  data : PeakData A.valuation (peakHalfLabels (ρ^2) B (secondDualTargetLabels y)) w
  scale : ρ≠0
  small : A.valuation ρ<1
  label : ∀ i, A.valuation (y i)≤1
  top : A.valuation (y 29)=1
  odd : A.valuation (direction y ρ B)=1
  unit : w.f.fst=1
  const : A.valuation w.c.fst≤1
  low : ∀ j, A.valuation (entries (peakRegularRow w) (direction y ρ B) j)<1

namespace RegularModel
variable (h : RegularModel A y ρ B w)
include h

theorem ratio_bound (i : Fin 31) : A.valuation (Labels.ratios y i)≤1 := by
  unfold Labels.ratios
  split
  · exact h.label i
  rw [map_div₀,h.top,div_one]
  exact h.label i

variable [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
include hc

theorem heads [CharZero (ResidueField A)] (z : K)
    (ge : A.valuation ρ≤A.valuation z) (lt : A.valuation z<1)
    (u : Fin 9→A)
    (hu : Reduction.Represents A.subtype grades (entries (peakRegularRow w) (direction y ρ B)) z u) :
    Heads (FiniteLayer.pack 0 (red A w.c.fst) (IsLocalRing.residue A ∘ u)
      (red A ∘ atScale (Labels.ratios y) ρ z)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let z0 := liftTo A z lt.le
  let c := liftTo A w.c.fst h.const
  have p := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.scale)
  have pz := p.trans_le ge
  have nz := A.valuation.ne_zero_iff.mp pz.ne'
  have bound (i : Fin 31) : A.valuation (atScale (Labels.ratios y) ρ z i)≤1 := by
    rw [atScale,map_mul,map_pow,map_div₀]
    exact (mul_le_of_le_one_right zero_le (h.ratio_bound i)).trans
      (pow_le_one₀ zero_le ((div_le_one₀ pz).mpr ge))
  let t (i : Fin 31) := liftTo A _ (bound i)
  let x := FiniteLayer.pack z0 c u t
  let d := direction y ρ B
  have dn := A.valuation.ne_zero_iff.mp (h.odd.trans_ne one_ne_zero)
  have yn := A.valuation.ne_zero_iff.mp (h.top.trans_ne one_ne_zero)
  have zero : IsLocalRing.residue A z0=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact lt
  have sol : solved (targetWord (rat A.subtype ∘ x)) (column (rat A.subtype ∘ x)) d := by
    let j := TrivSqZeroExt.inlHom K K
    let r := column (A.subtype ∘ x)
    let o := (peakBi d)
    have er : FiniteLayer.vary r d=peakRegularRow w :=
      packing A.subtype z0 c u t (peakRegularRow w) d dn h.unit rfl hu
    have ew : vary (mapInput (rat j) r) o=w := row_at w h.data.pure _ _ er
    have ey : Direction.labels (j ∘ targetWord (A.subtype ∘ x)) o=
        peakHalfLabels (ρ^2) B (secondDualTargetLabels y) := by
      unfold x
      rw [map_pack]
      exact polar_to_regular y yn _ B ρ z rfl nz _ _ d dn rfl
    intro i
    change rows (NormalB.target (Direction.labels (j ∘ targetWord (A.subtype ∘ x)) o))
      (vary (mapInput (rat j) r) o) i=0
    rw [ey,ew,h.data.solve,Pi.zero_apply]
  have g := jet_initial (rat A.subtype) A.subtype_injective (rat (IsLocalRing.residue A)) x
    (fun e=>nz (congrArg (fun a:A=>(a:K)) e)) zero d dn sol
  change Heads (IsLocalRing.residue A ∘ FiniteLayer.pack z0 c u t) at g
  have e : IsLocalRing.residue A ∘ t=red A ∘ atScale (Labels.ratios y) ρ z :=
    funext (fun i=>(red_of (t i)).symm)
  rw [map_pack,zero,e,←red_of c] at g
  exact g

#print axioms ratio_bound
#print axioms heads
end RegularModel

#print axioms direction
#print axioms RegularModel
end JetFinite
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegScale (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
namespace JetFinite.RegularModel
open FiniteLayer
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {w : RowInput (DualNumber K)}
    {y : Fin 31→K} {ρ B : K}
    (h : JetFinite.RegularModel A y ρ B w) (hc : CenteredAtZero A.valuation)
include h hc

theorem exact_weight [IsAlgClosed K] :
    ∃ u : Fin 9→A, Reduction.Represents A.subtype grades
      (entries (peakRegularRow w) (direction y ρ B)) ρ u := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  apply (FiniteLayer.reduction A).force grades positive _ h.low ρ h.scale
  intro z ge lt u hu
  have n := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.scale)
  let l := atScale (Labels.ratios y) ρ z
  have sm (i : Fin 31) (e : weight i.val≠0) : red A (l i)=0 := by
    have v : A.valuation (l i)<1 := by
      unfold l atScale
      rw [map_mul,map_pow,map_div₀]
      exact (mul_le_of_le_one_right zero_le (h.ratio_bound i)).trans_lt
        (pow_lt_one₀ zero_le ((div_lt_one₀ (n.trans ge)).mpr ge) e)
    exact (red_vanish v.le).mpr v
  obtain ⟨s,d,x,r,a,q,b,g,t⟩ := leading _ (h.heads hc z ge.le lt u hu)
  change IsLocalRing.residue A (u 0)=(2*red A (l 30)-red A (l 27))/3 at a
  rw [sm 30 (by decide),sm 27 (by decide)] at a
  norm_num at a
  change IsLocalRing.residue A (u 7)=IsLocalRing.residue A (u 0)/3 at q
  rw [a,zero_div] at q
  have v : IsLocalRing.residue A (u 6)=0 := by
    change 972*(IsLocalRing.residue A (u 6)-(2*red A (l 30)-red A (l 27))/18)^2=
      -48*red A (l 28)-5*red A (l 27)^2-40*red A (l 27)*red A (l 30)+
      60*red A (l 25)+40*red A (l 30)^2 at t
    rw [sm 30 (by decide),sm 27 (by decide),sm 28 (by decide),sm 25 (by decide)] at t
    exact eq_zero_of_pow_eq_zero (n:=2) (by linear_combination t/972)
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact d
  · exact s
  · exact g
  · exact x
  · exact v
  · exact q
  exact r

theorem square [IsAlgClosed K] [CharZero (ResidueField A)]
    (e30 : A.valuation (y 30)<1) (e27 : A.valuation (y 27)<1) :
    let v := A.valuation
    let z := w.t.fst/ρ^2
    v z≤1 ∧ 972*(red A z)^2= -48*red A (y 28)+60*red A (y 25/y 29) := by
  obtain ⟨u,e⟩ := h.exact_weight hc
  have eq : w.t.fst/ρ^2=(u 6:K) := by
    have t : w.t.fst=ρ^2*(u 6:K) := e 6
    rw [t,mul_div_cancel_left₀ _ (pow_ne_zero _ h.scale)]
  have tag : atScale (Labels.ratios y) ρ ρ=Labels.ratios y := by
    funext i
    rw [atScale,div_self h.scale,one_pow,one_mul]
  have v := h.heads hc ρ le_rfl h.small u e
  rw [tag] at v
  have r := (leading _ v).2.2.2.2.2.2.2.2
  have t : A.valuation (y 27/y 29)<1 := by rw [map_div₀,h.top,div_one];exact e27
  let p := red A (y 30)
  let q := red A (y 27/y 29)
  change 972*(IsLocalRing.residue A (u 6)-(2*p-q)/18)^2=
    -48*red A (y 28)-5*q^2-40*q*p+60*red A (y 25/y 29)+40*p^2 at r
  have hp : p=0 := (red_vanish e30.le).mpr e30
  have hq : q=0 := (red_vanish t.le).mpr t
  dsimp only
  rw [eq,red_of]
  refine ⟨A.valuation_le_one _,?_⟩
  rw [hp,hq] at r
  linear_combination r

#print axioms exact_weight
#print axioms square
end JetFinite.RegularModel
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixRange1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixRange2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixRange3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixRange4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixRange5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixRange6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixRange7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixRange8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixRange9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing

variable {Ω : Type} [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem peak_regular_cleared (U : ValuationSubring Ω) (t a b c : Ω)
    (ht : U.valuation t≤1) (ha : U.valuation a≤1)
    (hb : U.valuation b≤1) (hc : U.valuation c=1)
    (e : 972*(red U t)^2= -48*red U a+60*red U (b/c)) :
    U.valuation ((972*t^2+48*a)*c-60*b)<1 := by
  have hn := U.valuation.ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  have hb' : U.valuation (b/c)≤1 := by rw [map_div₀,hc,div_one];exact hb
  have u : red U (b/c)*red U c=red U b := by rw [←red_mul hb' hc.le,div_mul_cancel₀ _ hn]
  have n (i : ℕ) : reads U (i:Ω) (i:ResidueField U) := by
    have z := read_scalar (i:U)
    change reads U (U.subtype i) (residue U i) at z
    rw [map_natCast,map_natCast] at z
    exact z
  have p := reads.of_le ht
  have v := ((((n 972).mul (p.mul p)).add ((n 48).mul (reads.of_le ha))).mul
    (reads.of_le hc.le)).sub ((n 60).mul (reads.of_le hb))
  have h : (972*(red U t*red U t)+48*red U a)*red U c-60*red U b=0 := by
    linear_combination red U c*e+60*u
  norm_num only [Nat.cast_ofNat] at v
  rw [h] at v
  rw [sq]
  exact (red_vanish v.1).mp v.2

variable [IsAlgClosed Ω] (f : PencilSource→+*Ω)

/-- The coefficient detected after adjoining the cube and square roots
descends as a quotient of the original quartic and sixth entries. -/
theorem second_peak_six_compact (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (root : Z^3=(f secondOriginalEvenRow.f)⁻¹)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1)
    (ht : U.valuation (secondPeakInputAt f Z B).t.fst≤1)
    (hk : U.valuation (secondPeakInputAt f Z B).c.fst≤1) :
    False := by
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let _ : CharZero (ResidueField U) := residual_charZero hc
  let z := f ∘ secondOriginalTargetLabels
  let v := U.valuation
  let w := secondPeakInputAt f Z B
  have labels (j : Fin 31) : v (z j)≤1 := (hu.le_one _).mpr (second_target_integral q j)
  have exactLabel (j : Fin 31) (e : dst₂ j%2=0) : z j=f (secondTrueY j) := by
    change f (secondOriginalTargetLabels j)=_
    rw [secondOriginalTargetLabels,MultiplicationBudget.StagesB.scale,e,pow_zero,mul_one] <;> rfl
  have unit : v (z 29)=1 := by
    rw [exactLabel 29 (by decide)]
    exact (hu.eq_one _).mpr (secondAdic_trueLabels_unit q 29)
  have tiny (j : Fin 31) (e : dst₂ j%2=1) : v (z j)<1 := by
    apply (hu.lt_one _).mpr
    rw [secondV,secondAdic_target_exact,e,pow_one]
    exact secondAdic_trueParam_small q
  obtain ⟨ρ,hr⟩ := IsAlgClosed.exists_pow_nat_eq Z (by decide : 0<2)
  have hn : ρ≠0 := fun e=>hZ (by rw [←hr,e,sq,zero_mul])
  have hr' : v ρ<1 := peak_take_root 2 (by rw [←map_pow,hr];exact hs)
  have hx := second_peak_six_polar_excluded f q U hu hZ hs h ha hf ht hk
  have vf : v w.f.fst=1 := by rw [show w.f.fst=1 from hf,map_one]
  obtain ⟨live,small⟩ := h.regular_entries hc ha vf ht hk hx
  have M : JetFinite.RegularModel U z ρ B w := by
    refine ⟨?_,hn,hr',labels,unit,?_,hf,hk,?_⟩
    · rw [hr];exact h
    · rw [JetFinite.direction,hr];exact live
    rw [JetFinite.direction,hr]
    exact small
  obtain ⟨bound,eq⟩ := M.square hc (tiny 30 (by decide)) (tiny 27 (by decide))
  let t := secondOriginalEvenRow.t/secondOriginalEvenRow.f
  have fromOriginal : w.t.fst/ρ^2=f t := by
    change Z^4*f secondOriginalEvenRow.t/ρ^2=f (secondOriginalEvenRow.t/secondOriginalEvenRow.f)
    rw [hr,map_div₀,div_eq_mul_inv (f _),←root,pow_succ Z 3]
    field_simp <;> ring
  have small' := peak_regular_cleared U _ _ _ _ bound (labels 28) (labels 25) unit eq
  rw [fromOriginal] at bound small'
  rw [exactLabel 28 (by decide),exactLabel 25 (by decide),exactLabel 29 (by decide)] at small'
  apply second_peak_regular_nosquare q ho t ((hu.le_one _).mp bound)
  apply (hu.lt_one _).mp
  rw [map_sub f,map_mul f,map_add f,map_mul f,map_mul f,map_mul f,map_pow f,
    map_ofNat f,map_ofNat f,map_ofNat f]
  exact small'

#print axioms peak_regular_cleared
#print axioms second_peak_six_compact



/-- The exceptional finite chart and the ordinary finite chart have
both been removed on the original odd-inertia places. -/
def secondWideSixPeak (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let v := secondV q
  secondSixPeak q ∧ ((v z.f)^4 < (v z.t)^3 ∨ (v z.f)^2 < v z.c)

theorem second_six_must_escape (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondWideSixPeak q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let z := secondOriginalEvenRow
  let v := secondV q
  obtain ⟨U,A,B,hu,hA,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  let V := U.valuation
  have hp : 0<V (f z.f) := zero_lt_one.trans ((hu.one_lt _).mpr h.1)
  have er : V A^3=(V (f z.f))⁻¹ := by rw [←map_pow,hA,map_inv₀]
  refine ⟨h,?_⟩
  by_contra! e
  apply second_peak_six_compact f q ho U hu h₀ h₁ hA H ha hf
  · change V (A^4*f z.t)≤1
    have ht : V (f z.t)^3≤V (f z.f)^4 := by
      rw [←map_pow,←map_pow,←map_pow,←map_pow,hu.le,map_pow,map_pow]
      exact e.1
    apply peak_take_weak_root (by decide : (3:ℕ)≠0)
    rw [map_mul,map_pow,mul_pow,←pow_mul,show 4*3=3*4 by decide,pow_mul,er,
      inv_pow,mul_comm,←div_eq_mul_inv]
    exact (div_le_one₀ (pow_pos hp _)).mpr ht
  change V (A^6*f z.c)≤1
  have hk : V (f z.c)≤V (f z.f)^2 := by
    rw [←map_pow,←map_pow,hu.le,map_pow]
    exact e.2
  rw [map_mul,map_pow,show (6:ℕ)=3*2 by decide,pow_mul,er,inv_pow,mul_comm,←div_eq_mul_inv]
  exact (div_le_one₀ (pow_pos hp _)).mpr hk

open scoped Classical in
theorem second_six_cut (ι : Fintype SecondActualPrime) :
    (secondOddPoles ι).filter secondSixPeak=(secondOddPoles ι).filter secondWideSixPeak := by
  ext q
  rw [Finset.mem_filter,Finset.mem_filter]
  exact and_congr_right fun hq => ⟨second_six_must_escape q ((mem_secondOddPoles ι q).mp hq).2,
    fun h=>h.1⟩

open scoped Classical in
theorem I₂_mod_further_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondWideSixPeak).card+(S.filter secondEightPeak).card)%2 := by
  have e := I₂_mod_four_regions ι
  dsimp only at e
  rw [second_six_cut] at e
  exact e

#print axioms secondWideSixPeak
#print axioms second_six_must_escape
#print axioms second_six_cut
#print axioms I₂_mod_further_regions

end
end MultiplicationBudget.BReflection.Semilinear
