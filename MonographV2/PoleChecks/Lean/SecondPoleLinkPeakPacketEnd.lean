import SecondPoleLinkPeakCount
import SecondPoleLinkPeakPlaces
import SixthBranchBoundary
import FirstPeakScalar
import SecondPoleLinkPeakOver
import SecondPoleLinkPeakForce
import SecondPoleLinkPeakJetCharts

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakPacket1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakPacket2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakPacket3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakPacket4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakPacket5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakPacket6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakPacket7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakPacket8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakPacket9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.RatJet
open MF25.ReflectionSixthPacket.RatJet.Sixth
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail

/-- The full eleven-row first weighted table, specialized to a zero
direction square and two vanishing odd-power labels. -/
theorem peak_packet_relation {E : Type} [Field E] [CharZero E] (x : ℕ→E)
    (h : First.table.rows x) (h4 : x 4=0) (h10 : x 10=0) (h11 : x 11=0) :
    x 5=0 ∧ x 13=0 ∧ 2*x 12^2=5*x 16 := by
  obtain ⟨sol,p,q⟩ := (First.table_valid E x).mp h
  change evalR 42 x First.last1=0 at p
  change evalR 42 x First.last3=0 at q
  rw [First.lastP] at p
  rw [First.lastQ] at q
  have hL : ell x=0 := by rw [ell,h10,h11];ring
  have hw : x 13=0 := by
    by_contra hn
    exact (first_split p q hn).2.1 hL
  have he := Boundary.side_zero x h hw
  have hv : x 4=evalR 42 x First.value4 := sol 4 (by decide)
  rw [h4,First.solved_value] at hv
  norm_num [First.vForm,Form.eval,he,hw,h10] at hv
  exact ⟨he,hw,by linear_combination -20*hv⟩

theorem second_peak_packet_unit (q : SecondActualPrime) :
    secondV q (2*secondTrueY 28^2-5*secondTrueY 24)=1 := by
  let y : Fin 31 → L 31 := fun i => algebraMap P31 (L 31) (MvPolynomial.X i)
  have hy : AlgebraicIndependent ℚ y := labels_independent (MvPolynomial.X : Fin 31 → MvPolynomial (Fin 31) ℚ)
    (MvPolynomial.algebraicIndependent_X _ ℚ)
  let p : MvPolynomial (Fin 31) ℚ := 2*MvPolynomial.X 28^2-5*MvPolynomial.X 24
  have hn : 2*y 28^2-5*y 24≠0 := by
    intro hz
    have h : MvPolynomial.aeval y p=0 := by
      simp only [p,map_sub,map_mul,map_pow,map_ofNat,MvPolynomial.aeval_X]
      exact hz
    have he : p=0 := algebraicIndependent_iff.mp hy p h
    have h1 := congrArg (MvPolynomial.aeval (fun _ : Fin 31 => (1:ℚ))) he
    norm_num [p] at h1
  let φ : L 31 →+* PencilSource := (baseEmbedding familyTwo familyTwo_injective).comp C
  have hu : secondV q (φ (2*y 28^2-5*y 24))=1 := secondAdic_constant_unit q hn
  rw [map_sub,map_mul,map_mul,map_pow,map_ofNat,map_ofNat] at hu
  exact hu

theorem second_peak_packet_excluded (q : SecondActualPrime)
    {Ω : Type} [Field Ω] (f : PencilSource→+*Ω) (U : ValuationSubring Ω)
    (h : PeakOver (secondV q) f U.valuation) [CharZero (ResidueField U)]
    (x : ℕ→ResidueField U) (sol : First.table.rows x)
    (h4 : x 4=0) (h10 : x 10=0) (h11 : x 11=0)
    (h12 : x 12=red U (f (secondTrueY 28))) (h16 : x 16=red U (f (secondTrueY 24))) :
    False := by
  have hu := (h.eq_one _).mpr (second_peak_packet_unit q)
  rw [map_sub f,map_mul f,map_mul f,map_pow f,map_ofNat f,map_ofNat f] at hu
  have hz := (peak_packet_relation x sol h4 h10 h11).2.2
  rw [h12,h16,sq] at hz
  have hv (j : Fin 31) := ((h.eq_one _).mpr (secondAdic_trueLabels_unit q j)).le
  have five : reads U (5:Ω) 5 := by
    have l := read_scalar (5:U)
    change reads U (U.subtype 5) (residue U 5) at l
    rw [map_ofNat,map_ofNat] at l
    exact l
  have r := reads.of_le (hv 28)
  have e := (r.mul r).twice.sub (five.mul (reads.of_le (hv 24)))
  rw [hz,sub_self] at e
  rw [sq] at hu
  exact ((red_vanish e.1).mp e.2).ne hu

#print axioms peak_packet_relation
#print axioms second_peak_packet_unit
#print axioms second_peak_packet_excluded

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
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MF25.ReflectionSixthPacket.RatJet MF25.ReflectionSixthPacket.RatJet.Sixth
open IsLocalRing
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakPacketInput (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MultiplicationBudget.OrderedB

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

def peakPacketSlots (y : Fin 31→DualNumber K) (w : RowInput (DualNumber K)) : Column K :=
  ![w.a.fst,w.b.snd/w.g.snd,w.d.fst,w.s.fst,0,w.x.fst⁻¹,w.t.fst,peakParam y w/w.g.snd,
    w.c.fst-algebraMap ℚ K (2/27),w.r.snd/w.g.snd,(y 29).snd/w.g.snd]

omit [CharZero K] in
theorem peak_odd_cancel (g : K) (hg : g≠0) (u : DualNumber K) (hu : u.fst=0) :
    (peakBi g)*TrivSqZeroExt.inlHom K K (u.snd/g)=u :=
  peak_read_odd g hg u hu

theorem peak_packet_input (y : Fin 31→DualNumber K) (w : RowInput (DualNumber K))
    (hw : colors w) (hf : w.f.fst=1) (hg : w.g.snd≠0) :
    let j := TrivSqZeroExt.inlHom K K
    let o := (peakBi w.g.snd)
    Source.inputs (j ∘ peakPacketSlots y w) o=peakStub w := by
  let j := TrivSqZeroExt.inlHom K K
  let o := (peakBi w.g.snd)
  obtain ⟨a,b,d,f,g,_,t,_,c,s,r⟩ := hw
  apply rowInput_ext
  · exact peak_read_even _ a
  · change j (w.b.snd/w.g.snd)*o=w.b
    rw [mul_comm]
    exact peak_odd_cancel _ hg _ b
  · exact peak_read_even _ d
  · exact TrivSqZeroExt.ext hf.symm f.symm
  · exact TrivSqZeroExt.ext g.symm rfl
  · rfl
  · exact peak_read_even _ t
  · rfl
  · change j (w.c.fst-algebraMap ℚ K (2/27))+algebraMap ℚ (DualNumber K) (2/27)=_
    have e : j (algebraMap ℚ K (2/27))=algebraMap ℚ (DualNumber K) (2/27) := (rat j).commutes _
    rw [←e,←map_add,sub_add_cancel]
    exact peak_read_even _ c
  · exact peak_read_even _ s
  change j (w.r.snd/w.g.snd)*o=w.r
  rw [mul_comm]
  exact peak_odd_cancel _ hg _ r

theorem peak_packet_labels (z : Fin 31→K) (hz : z 29≠0) (Z B g : K) (hg : g≠0) :
    let y := peakHalfLabels Z B (secondDualTargetLabels z)
    let j := TrivSqZeroExt.inlHom K K
    let o := (peakBi g)
    Source.labels (j ∘ Labels.ratios z) (j Z) o (j ((y 29).snd/g))=y := by
  let y := peakHalfLabels Z B (secondDualTargetLabels z)
  let j := TrivSqZeroExt.inlHom K K
  let o := (peakBi g)
  have e : o*j ((y 29).snd/g)=y 29 := by
    apply peak_odd_cancel _ hg
    change Z^1*0=0
    rw [mul_zero]
  funext i
  dsimp only [Source.labels,Function.comp_apply,Labels.ratios]
  split
  · change j Z^((32-i.val)/2)*j (z i)=peakHalf Z B _ (secondDualTargetLabels z i)
    have even : secondDualTargetLabels z i=peakPrim (z i) := by
      change (if i.val%2=0 then peakPrim (z i) else peakBi (z i))=_
      exact ite_eq_left ‹i.val%2=0›
    rw [←map_pow,←map_mul,even]
    apply TrivSqZeroExt.ext
    · rfl
    change 0=Z^((32-i.val)/2)*0/B
    rw [mul_zero,zero_div]
  next h =>
    change o*j ((y 29).snd/g)*j Z^((29-i.val)/2)*j (z i/z 29)=
      peakHalf Z B _ (secondDualTargetLabels z i)
    have odd : secondDualTargetLabels z i=peakBi (z i) := by
      change (if i.val%2=0 then peakPrim (z i) else peakBi (z i))=_
      exact ite_eq_right h
    rw [e,←map_pow,mul_assoc,←map_mul,odd]
    have hi : (32-i.val)/2=(29-i.val)/2+1 := by omega
    apply TrivSqZeroExt.ext
    · change Z^1*0*_=Z^((32-i.val)/2)*0
      rw [mul_zero,zero_mul,mul_zero]
    change Z^1*0*0+(Z^1*z 29/B)*(Z^((29-i.val)/2)*(z i/z 29))=Z^((32-i.val)/2)*z i/B
    rw [hi,pow_one,pow_succ Z ((29-i.val)/2),mul_zero,zero_add,div_mul_eq_mul_div]
    congr 1
    calc
      _ = Z^((29-i.val)/2)*Z*((z i/z 29)*z 29) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hz]

theorem PeakData.packet_equations (h : PeakData v y w) (z : Fin 31→K)
    (hz : z 29≠0) (Z B : K) (hy : y=peakHalfLabels Z B (secondDualTargetLabels z))
    (hf : w.f.fst=1) (hg : w.g.snd≠0) (hx : w.x.fst≠0) :
    let j := TrivSqZeroExt.inlHom K K
    Source.generic (j ∘ Labels.ratios z) (j ∘ peakPacketSlots y w) (j Z)
      (peakBi w.g.snd)=0 := by
  let j := TrivSqZeroExt.inlHom K K
  let o := (peakBi w.g.snd)
  let x := peakPacketSlots y w
  have e : Source.labels (j ∘ Labels.ratios z) (j Z) o ((j ∘ x) 10)=y := by
    change Source.labels (j ∘ Labels.ratios z) (j Z) o (j ((y 29).snd/w.g.snd))=y
    rw [hy]
    exact peak_packet_labels z hz Z B _ hg
  have t : Source.inputs (j ∘ x) o=peakStub w := peak_packet_input y w h.pure hf hg
  have p : o*(j ∘ x) 7=peakEntry (NormalB.target y) w := peak_odd_cancel _ hg _ h.entry_zero
  have k : (j ∘ x) 5*w.x=1 := by
    change j (w.x.fst⁻¹)*w.x=1
    have he : j w.x.fst=w.x := peak_read_even _ h.pure.2.2.2.2.2.1
    exact (congrArg (fun a=>j (w.x.fst⁻¹)*a) he.symm).trans
      ((map_mul j _ _).symm.trans ((congrArg j (inv_mul_cancel₀ hx)).trans (map_one _)))
  change Source.generic (j ∘ Labels.ratios z) (j ∘ x) (j Z) o=0
  unfold Source.generic
  rw [e,t,p]
  change (trial (NormalB.target y) (peakStub w) (peakEntry (NormalB.target y) w)).vector
    ((j ∘ x) 5)=0
  rw [peak_trial (NormalB.target_top y)]
  exact peak_polar_vector (NormalB.target_top y) h.solve k

#print axioms peakPacketSlots
#print axioms peak_odd_cancel
#print axioms peak_packet_input
#print axioms peak_packet_labels
#print axioms PeakData.packet_equations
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
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MF25.ReflectionSixthPacket.RatJet MF25.ReflectionSixthPacket.RatJet.Sixth
open IsLocalRing
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakPacketTail (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.packet_small (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : 1<A.valuation w.x.fst) :
    w.g.snd≠0 ∧ ∀ i, A.valuation (peakPacketSlots y w i)<1 := by
  let v := A.valuation
  have hf' : v w.f.fst=1 := by rw [hf,map_one]
  obtain ⟨g,u,b,p,r,d,s,t,c⟩ := h.six_polar hc ha hf' ht hk hx
  have l {a : K} (e : v a<1) : v (a/w.g.snd)<1 := by rw [map_div₀,g,div_one];exact e
  have ex : v w.x.fst⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hx)).mpr hx
  have ec : v (w.c.fst-algebraMap ℚ K (2/27))<1 := by
    have h27 : v 27=1 := by simpa using hc.integer_unit 27 (by decide)
    have e : 27*(w.c.fst-algebraMap ℚ K (2/27))=27*w.c.fst-2*w.f.fst^2 := by
      rw [hf]
      norm_num
      ring
    rw [←e,map_mul,h27,one_mul] at c
    exact c
  refine ⟨v.ne_zero_iff.mp (g.trans_ne one_ne_zero),?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact l b
  · exact d
  · exact s
  · exact (map_zero v).trans_lt zero_lt_one
  · exact ex
  · exact t
  · exact l p
  · exact ec
  · exact l r
  exact l u

theorem PeakData.packet_table [IsAlgClosed K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) [CharZero (ResidueField A)] (z : Fin 31→K)
    (hz : A.valuation (z 29)=1) (hb : ∀ i,A.valuation (z i)≤1)
    (Z B : K) (hZ : Z≠0) (hL : A.valuation Z<1)
    (hy : y=peakHalfLabels Z B (secondDualTargetLabels z))
    (ha : A.valuation w.a.fst<1) (hf : w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : 1<A.valuation w.x.fst) :
    ∃ u : Column A, u 4=0 ∧
      First.table.rows (pack (Labels.six (red A ∘ Labels.ratios z)) (IsLocalRing.residue A ∘ u)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨hg,small⟩ := h.packet_small hc ha hf ht hk hx
  have hn := A.valuation.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hm : Labels.ratios z 29=1 := div_self hn
  have bound (j : Fin 31) : A.valuation (Labels.ratios z j)≤1 := by
    unfold Labels.ratios
    split
    · exact hb j
    rw [map_div₀,hz,div_one]
    exact hb j
  have hn' := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  exact peak_force hm bound (x:=peakPacketSlots y w) rfl hg hZ hL small
    (h.packet_equations z hn Z B hy hf hg hn')

#print axioms PeakData.packet_small
#print axioms PeakData.packet_table
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakPacketEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakPacketEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakPacketEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakPacketEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakPacketEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakPacketEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakPacketEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakPacketEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakPacketEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.RatJet.Sixth
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : PencilSource→+*Ω)

/-- In the actual second pencil, a finite quartic and constant at the
sixth normalization force the quotient parameter to be integral.
The odd residue degree need not be transported to Ω. -/
theorem second_peak_six_polar_excluded (q : SecondActualPrime) (U : ValuationSubring Ω)
    (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1)
    (ht : U.valuation (secondPeakInputAt f Z B).t.fst≤1)
    (hk : U.valuation (secondPeakInputAt f Z B).c.fst≤1) :
    U.valuation (secondPeakInputAt f Z B).x.fst≤1 := by
  by_contra! hx
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let _ : CharZero (ResidueField U) := residual_charZero hc
  let z := f ∘ secondOriginalTargetLabels
  let v := U.valuation
  have labels (j : Fin 31) : v (z j)≤1 := (hu.le_one _).mpr (second_target_integral q j)
  have exactLabel (j : Fin 31) (e : dst₂ j%2=0) : z j=f (secondTrueY j) := by
    change f (secondOriginalTargetLabels j)=_
    rw [secondOriginalTargetLabels,MultiplicationBudget.StagesB.scale,e,pow_zero,mul_one]
  have unit : v (z 29)=1 := by
    rw [exactLabel 29 (by decide)]
    exact (hu.eq_one _).mpr (secondAdic_trueLabels_unit q 29)
  have tiny (j : Fin 31) (e : dst₂ j%2=1) : v (z j)<1 := by
    apply (hu.lt_one _).mpr
    rw [secondV,secondAdic_target_exact,e,pow_one]
    exact secondAdic_trueParam_small q
  obtain ⟨u,h4,rows⟩ := h.packet_table hc z unit labels Z B hZ hs rfl ha hf ht hk hx
  let x := pack (Labels.six (red U ∘ Labels.ratios z)) (residue U ∘ u)
  apply second_peak_packet_excluded q f U hu x rows
  · change residue U (u 4)=0
    rw [h4,map_zero]
  · exact (red_vanish (labels 30)).mpr (tiny 30 (by decide))
  · have small : v (z 27/z 29)<1 := by
      rw [map_div₀,unit,div_one]
      exact tiny 27 (by decide)
    exact (red_vanish small.le).mpr small
  · exact congrArg (red U) (exactLabel 28 (by decide))
  exact congrArg (red U) (exactLabel 24 (by decide))

#print axioms second_peak_six_polar_excluded

end
end MultiplicationBudget.BReflection.Semilinear
