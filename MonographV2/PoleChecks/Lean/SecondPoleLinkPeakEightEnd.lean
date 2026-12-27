import SecondPoleLinkPeakShiftMagnitude
import SecondPoleLinkPeakPlaces
import SecondPoleLinkPeakTenTransport
import SecondPoleLinkPeakEightBounded
import FirstPeakOcticLift
import SecondPoleLinkPeakExtraEightProduct
import FirstPeakOcticFinite
import FirstPeakLimits
import FirstPeakPoleRows
import SecondPoleLinkPeakTenOdd

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightProbe1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
def octicProbe (y : Fin 31→R) (w : RowInput R) (p : R) :=
  Octic.family (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim p) (peakBi 1) true

theorem octic_probe_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R)
    (w : RowInput R) (p : R) :
    tenMap f (octicProbe y w p)=octicProbe (f ∘ y) (peakFwd f w) (f p) := by
  have h := Octic.family_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim p) (peakBi 1)
  rw [ten_labels_map,ten_slots_map,ten_unit,ten_prim] at h
  exact congrFun h true
end

theorem PeakData.octic_probe_up (h : PeakData A.valuation y w) :
    let Y := NormalB.target y
    let T := sectionT Y w
    let P := pOf Y T
    let V := vOf Y T
    octicProbe (peakJetLabels y 1) (tenJet w 1) (peakParam y w)=P.coeff 5-P.coeff 8*V.coeff 5 := by
  let Y := NormalB.target y
  have z : vary (peakFwd peakPrim (tenJet w 1)) (peakBi 1)=
      peakTenCut w := by
    obtain ⟨a,b,d,f,g,_⟩ := h.pure
    apply rowInput_ext
    · exact peak_read_even _ a
    · change peakBi 1*peakPrim (w.b.snd/1)=w.b
      rw [div_one];exact ten_odd _ b
    · exact peak_read_even _ d
    · exact peak_read_even _ f
    · change peakBi 1*peakPrim (w.g.snd/1)=w.g
      rw [div_one];exact ten_odd _ g
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    change peakBi (1:K)*0=0
    rw [mul_zero]
  have hp : peakBi 1*peakPrim (peakParam y w)=peakEntry Y w := ten_odd _ h.entry_zero
  have pre : prefixT Y (peakTenCut w) (peakEntry Y w)=sectionT Y w := by
    rw [peakEntry,section_h (NormalB.target_top y)]
    exact recovers_section Y w
  dsimp only
  unfold Y at hp pre
  rw [octicProbe,Octic.family,h.jet_labels 1 one_ne_zero,z,hp,trial,pre]
  rfl

theorem octic_probe_down (a : K) :
    octicProbe (Direction.single (3*a))
      (⟨0,a,1,0,0,0,0,0,0,0,0⟩ : RowInput K) 0=peakBi 1*peakPrim (5*a) := by
  let j := embed K
  let l := line K
  let z := Tenth.headWord 0 (3*a) a 1 0 0 0
  have yl : j ∘ Direction.single (3*a)=Direction.single (j (3*a)) := by
    funext i
    by_cases h : i.val=29 <;> simp [Direction.single,h]
  have d : vary (peakFwd j (⟨0,a,1,0,0,0,0,0,0,0,0⟩ : RowInput K)) l=
      Tenth.Head.raw z := by
    simp [vary,peakFwd,Tenth.Head.raw,Tenth.headWord,z,l,j]
  have rel : z 1=3*z 2 := by change j (3*a)=3*j a;rw [map_mul,map_ofNat]
  have e := Octic.values z (show z 0^(1+1)=0 from nil)
    (show z 7=0 from map_zero j) rel (show z 3=1 from map_one j)
    (show z 6=0 from map_zero j) (show z 4=0 from map_zero j) (show z 5=0 from map_zero j)
  change Octic.family (j ∘ Direction.single (3*a))
    (peakFwd j (⟨0,a,1,0,0,0,0,0,0,0,0⟩ : RowInput K)) (j 0) l true=l*j (5*a)
  have e5 : j (5*a)=5*j a := by rw [map_mul,map_ofNat]
  rw [Octic.family,yl,square_label,d,e5]
  exact e.2.trans (by change 5*l*j a=l*(5*j a);ring)

#print axioms octicProbe
#print axioms octic_probe_map
#print axioms PeakData.octic_probe_up
#print axioms octic_probe_down

theorem PeakData.octic_shift [Algebra PencilField K]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hd : w.d.fst=1) (hf : A.valuation w.f.fst<1) :
    A.valuation w.s.fst≤max 1 (A.valuation w.t.fst) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  let Y := NormalB.target y
  let W := secW Y w
  let v := A.valuation
  by_contra! pole
  obtain ⟨big,lt⟩ := max_lt_iff.mp pole
  obtain ⟨_,_,_,lw,g,_⟩ := h.octic_big hc ha hf big lt
  have he := h.entry_small hc ha
  have rel : red A (y 29).snd=3*red A w.b.snd := by
    have formula : (W.coeff 1).snd=3*w.b.snd-(y 29).snd := by
      have e : W.coeff 1=3*w.b-Y.coeff 29 :=
        (actual_second_H_constant (NormalB.target_top y) w).2.2.2.1
      rw [e,show Y.coeff 29=y 29 from peak_target_coeff y 29]
      change 3*w.b.snd+0*w.b.fst-(y 29).snd=_
      ring
    have q := reads.of_le h.b
    have k := (q.twice.add q).sub (reads.of_le h.second)
    rw [show 2*w.b.snd+w.b.snd-(y 29).snd=(W.coeff 1).snd by rw [formula];ring] at k
    linear_combination -(k.2.symm.trans ((red_vanish lw.le).mpr lw))
  obtain ⟨t,up,down⟩ := h.ten_label_lift
  let b := red A w.b.snd
  let p := liftTo A _ he.le
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      0,0,0,0,0,0⟩
  let e := octicProbe t q p
  have dd (x : K) (r : v x≤1) : IsLocalRing.residue A (liftTo A x r)=red A x :=
    (red_of (liftTo A x r)).symm
  have wu : peakFwd A.subtype q=tenJet w 1 := by
    simp only [tenJet,peakTenCut,peakJetCoordinates,peakFwd,q,div_one]
    rfl
  have wd : peakFwd (IsLocalRing.residue A) q=(⟨0,b,1,0,0,0,0,0,0,0,0⟩ : RowInput (ResidueField A)) := by
    simp only [peakFwd,q,dd,map_zero,b,(reads.of_lt ha).2,(reads.of_lt hf).2,
      (reads.of_lt g).2,hd,red_one]
  have u := octic_probe_map A.subtype t q p
  rw [up,wu,show A.subtype p=peakParam y w from rfl,h.octic_probe_up] at u
  have u' : v (A.subtype e.snd)<1 := by
    have r := h.octic_seven hc ha hf big lt
    dsimp only at r
    rw [←u] at r
    change v (1*A.subtype e.snd)<1 at r
    rwa [one_mul] at r
  have d := octic_probe_map (IsLocalRing.residue A) t q p
  rw [down,wd,show IsLocalRing.residue A p=0 from (dd _ he.le).trans ((reads.of_lt he).2),
    rel,octic_probe_down] at d
  have d' := congrArg TrivSqZeroExt.snd d
  change 1*IsLocalRing.residue A e.snd=0*0+1*(5*b) at d'
  have e0 : IsLocalRing.residue A e.snd=0 := (red_of e.snd).symm.trans (reads.of_lt u').2
  rw [one_mul,zero_mul,zero_add,one_mul,e0] at d'
  have b0 : b=0 := (mul_eq_zero.mp d'.symm).resolve_left (by norm_num)
  have u0 : red A (y 29).snd=0 := rel.trans (by rw [show red A w.b.snd=0 from b0,mul_zero])
  exact h.ten_live.elim (fun m=>m u0)
    (fun m=>m.elim (fun x=>x b0) (fun x=>x (reads.of_lt g).2))

#print axioms PeakData.octic_shift
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightGrowth1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K]

theorem octic_even_growth [CharZero (ResidueField A)] {Y : K[X]} {w : RowInput K}
    (h : Peak.Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (f : A.valuation w.f<1) (t : 1<A.valuation w.t)
    (k : A.valuation w.s≤A.valuation w.t) (hr : w.r=0) :
    A.valuation (w.t⁻¹*w.s)<1 ∧ A.valuation ((w.t⁻¹)^2*w.c*w.s)<1 := by
  let v := A.valuation
  let z := w.t⁻¹
  have z0 : z*w.t=1 := inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans t))
  have q := Wide.lens_of (w:=w) t le_rfl k (by rw [hr,map_zero];exact zero_le)
  have s : v (z*w.s)≤1 := q.s
  have r : v (z*w.r)<1 := by rw [hr,mul_zero,map_zero];exact zero_lt_one
  have y := Wide.upper h hc q
  have hs : v (z*w.s)<1 := by
    rcases le_or_gt (v (z*w.c)) 1 with l|l
    · have r0 : v (z*(z*w.c))<1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right zero_le l).trans_lt q.small
      rw [←mul_assoc,←sq] at r0
      have m0 := (Wide.thin_direction h hc q z0 r0).1
      rw [(reads.of_lt a).2,mul_zero,zero_div] at m0
      exact (red_vanish s).mp m0
    exact (red_vanish s).mp (Wide.high_constant q y
      ((h.all_integral hc).2.1 6) (h.p11 hc) l).1
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  refine ⟨hs,?_⟩
  · have r0 := (reads.of_lt r).2
    have e := y.ten
    rw [z0,red_one,(reads.of_lt hs).2,r0,(reads.of_lt f).2] at e
    have j := (red_vanish e.1).mp (by simpa using e.2)
    change v (2*(z*w.c)*(z*w.s))<1 at j
    rwa [show 2*(z*w.c)*(z*w.s)=2*(z^2*w.c*w.s) by ring,map_mul,two,one_mul] at j

theorem PeakData.octic_growth (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hd : w.d.fst=1) (hf : A.valuation w.f.fst<1)
    (t : 1<A.valuation w.t.fst) :
    let v := A.valuation
    let z := w.t.fst⁻¹
    v (z*w.s.fst)<1 ∧ v (z*w.r.snd)≤1 ∧ v (z^2*w.c.fst*w.s.fst)<1 ∧
      v (z^2*w.c.fst*w.r.snd)≤1 ∧ v (z^2*w.c.fst*peakParam y w)≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  have s := h.octic_shift hc ha hd hf
  rw [max_eq_right t.le] at s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rr⟩ := h.pure
  obtain ⟨ss,cs⟩ := octic_even_growth h.even hc ha hf t s rr
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have pair := h.ten_pair hc
  have r := pair.linear_bound (h.ten_five hc) three t s
  obtain ⟨e,b⟩ := pair.odd_products t.le le_rfl s r
  have tp := zero_lt_one.trans t
  have zm (x : K) (hx : v (w.c.fst*x)≤v w.t.fst^2) :
      v ((w.t.fst⁻¹)^2*w.c.fst*x)≤1 := by
    rwa [mul_assoc,map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_iff₀ (pow_pos tp _),mul_one]
  refine ⟨ss,?_,cs,zm _ b,zm _ e⟩
  rwa [map_mul,map_inv₀,inv_mul_le_iff₀ tp,mul_one]

theorem PeakData.octic_short (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hd : w.d.fst=1) (hf : A.valuation w.f.fst<1)
    (t : A.valuation w.t.fst≤1) (n : (3*red A w.t.fst+3)^2≠30) :
    A.valuation w.s.fst<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have s := h.octic_shift hc ha hd hf
  rw [max_eq_left t] at s
  obtain ⟨_,b,_,_,g,_,_,_,_,_,r⟩ := h.pure
  have zero {x : K} (hx : x=0) : A.valuation x<1 := by rw [hx,map_zero];exact zero_lt_one
  have m := h.even
  rcases le_or_gt (A.valuation w.c.fst) 1 with c|c
  · have e := m.low_specialization hc ha (zero b) t c s (zero r).le
    have pair := Octic.finite _ e (reads.of_lt ha).2 (reads.of_lt (zero b)).2
      (show red A w.d.fst=1 by rw [hd,red_one]) (reads.of_lt hf).2 (reads.of_lt (zero g)).2
      rfl rfl n
    exact (red_vanish s).mp pair.1
  exact (red_vanish s).mp (m.pole_rows hc t s (zero r).le c).1

#print axioms octic_even_growth
#print axioms PeakData.octic_growth
#print axioms PeakData.octic_short
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightDescent1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

omit [CharZero K] in
theorem octic_no30_iff (x : K) (hx : A.valuation x≤1) :
    (3*red A x+3)^2=30 ↔ A.valuation ((3*x+3)^2-30)<1 := by
  let d := liftTo A x hx
  have r : IsLocalRing.residue A ((3*d+3)^2-30)=0 ↔
      A.valuation (A.subtype ((3*d+3)^2-30))<1 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    rfl
  rw [map_sub,map_pow,map_add,map_mul,map_ofNat,map_ofNat,
    show IsLocalRing.residue A d=red A x from (red_of d).symm,sub_eq_zero] at r
  simp only [map_sub,map_pow,map_add,map_mul,map_ofNat] at r
  exact r

#print axioms octic_no30_iff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDescent2 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDescent3 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDescent4 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDescent5 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDescent6 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDescent7 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDescent8 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDescent9 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDescent10 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source


/-- The scaled quartic coefficient is t / d² in the original field.
The extension obtained by extracting the root need not have odd degree. -/
theorem second_peak_ratio_no30 (q : SecondActualPrime) (ho : Odd (secondInertia q))
    {Ω : Type} [Field Ω] (f : PencilSource→+*Ω)
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    (x : PencilSource) (hx : U.valuation (f x)≤1) :
    (3*red U (f x)+3)^2≠30 := by
  let v := secondV q
  let A := v.valuationSubring
  have e := v.isEquiv_valuation_valuationSubring
  have b : A.valuation x≤1 := e.le_one_iff_le_one.mp ((hu.le_one _).mp hx)
  intro h
  have z : U.valuation (f ((3*x+3)^2-30))<1 := by
    rw [map_sub,map_pow,map_add,map_mul,map_ofNat,map_ofNat]
    exact (octic_no30_iff _ hx).mp h
  have g := (octic_no30_iff _ b).mpr (e.lt_one_iff_lt_one.mp ((hu.lt_one _).mp z))
  let k := (secondTenK q).symm.toRingHom
  apply second_peak_no30 q ho (k (3*red A x+3))
  rw [←map_pow,g,map_ofNat]

theorem second_octic_short (q : SecondActualPrime) (ho : Odd (secondInertia q))
    {Ω : Type} [Field Ω] [CharZero Ω] (f : PencilSource→+*Ω)
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    (Z B : Ω) (hz : Z^2=(f secondOriginalEvenRow.d)⁻¹)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hd : (secondPeakInputAt f Z B).d.fst=1)
    (hf : U.valuation (secondPeakInputAt f Z B).f.fst<1)
    (ht : U.valuation (secondPeakInputAt f Z B).t.fst≤1) :
    U.valuation (secondPeakInputAt f Z B).s.fst<1 := by
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let z := secondOriginalEvenRow
  have e : (secondPeakInputAt f Z B).t.fst=f (z.t/z.d^2) := by
    change Z^4*f z.t=_
    rw [map_div₀,map_pow,div_eq_mul_inv,←inv_pow,show (4:ℕ)=2*2 from rfl,pow_mul,hz,mul_comm]
  apply h.octic_short hc ha hd hf ht
  rw [e] at ht ⊢
  exact second_peak_ratio_no30 q ho f U hu _ ht

#print axioms second_peak_ratio_no30
#print axioms second_octic_short

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightRaw1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

omit [CharZero K] in
theorem octic_raw {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (f : K→+*Ω) (U : ValuationSubring Ω)
    (hu : PeakOver v f U.valuation)
    (Z s t c : Ω) (D S T C : K) (hD : 1<v D)
    (hd : Z^2=(f D)⁻¹) (es : s=Z^5*f S) (et : t=Z^4*f T) (ec : c=Z^6*f C)
    (small : U.valuation t≤1 → U.valuation s<1)
    (big : 1<U.valuation t → U.valuation (t⁻¹*s)<1 ∧ U.valuation ((t⁻¹)^2*c*s)<1) :
    (v T≤v D^2 → v S^2<v D^5) ∧
    (v D^2<v T → v S^2<v D*v T^2 ∧ v C^2*v S^2<v D^3*v T^4) := by
  have dp := zero_lt_one.trans hD
  have p : U.valuation t≤1 ↔ v T≤v D^2 := by
    rw [et,show (4:ℕ)=2*2 from rfl,pow_mul,hd,inv_pow,mul_comm,←div_eq_mul_inv,←map_pow,
      ←map_div₀,hu.le_one,map_div₀,map_pow,div_le_one₀ (pow_pos dp _)]
  constructor
  · intro k
    have q := pow_lt_one₀ zero_le (small (p.mpr k)) (by decide : (2:ℕ)≠0)
    rw [←map_pow,es,mul_pow,←pow_mul,show 5*2=2*(5:ℕ) by decide,pow_mul,hd,inv_pow,mul_comm,
      ←div_eq_mul_inv,←map_pow,←map_pow,←map_div₀,hu.lt_one,map_div₀,map_pow,map_pow,
      div_lt_one₀ (pow_pos dp _)] at q
    exact q
  intro high
  have tp := (pow_pos dp _).trans high
  obtain ⟨a,b⟩ := big (lt_of_not_ge (fun e=>high.not_ge (p.mp e)))
  have norm : Z≠0 := by
    intro zero
    rw [zero,zero_pow (by decide : (2:ℕ)≠0)] at hd
    exact inv_ne_zero ((_root_.map_ne_zero f).mpr (v.pos_iff.mp dp)) hd.symm
  have iz : (Z^4)⁻¹ * Z^4=1 := inv_mul_cancel₀ (pow_ne_zero _ norm)
  have v₁ : (t⁻¹*s)^2=f (S^2/(D*T^2)) := by
    have q : (t⁻¹*s)^2=Z^2*(f T)⁻¹^2*f S^2 := by
      rw [et,es,mul_inv]
      calc
        _ = ((Z^4)⁻¹*Z^4)^2*(Z^2*(f T)⁻¹^2*f S^2) := by ring
        _ = _ := by rw [iz,one_pow,one_mul]
    rw [q,hd,map_div₀,map_mul,map_pow,map_pow,div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have v₂ : ((t⁻¹)^2*c*s)^2=f (C^2*S^2/(D^3*T^4)) := by
    have q : ((t⁻¹)^2*c*s)^2=(Z^2)^3*(f T)⁻¹^4*f C^2*f S^2 := by
      rw [et,es,ec,mul_inv]
      calc
        _ = ((Z^4)⁻¹*Z^4)^4*((Z^2)^3*(f T)⁻¹^4*f C^2*f S^2) := by ring
        _ = _ := by rw [iz,one_pow,one_mul]
    rw [q,hd,map_div₀,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,div_eq_mul_inv,mul_inv,
      inv_pow,inv_pow]
    ring
  have m := pow_lt_one₀ zero_le a (by decide : (2:ℕ)≠0)
  have n := pow_lt_one₀ zero_le b (by decide : (2:ℕ)≠0)
  rw [←map_pow,v₁,hu.lt_one,map_div₀,map_mul,map_pow,map_pow,
    div_lt_one₀ (mul_pos dp (pow_pos tp _))] at m
  rw [←map_pow,v₂,hu.lt_one,map_div₀,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    div_lt_one₀ (mul_pos (pow_pos dp _) (pow_pos tp _))] at n
  exact ⟨m,n⟩

#print axioms octic_raw
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source



theorem second_eight_band (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondEightPeak q) : secondEightBand q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let w := secondOriginalEvenRow
  obtain ⟨U,e,b,hu,hz,_,_,_,_,d,a,k,g⟩ := second_peak_eighth f q h
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let z := secondPeakInputAt f e b
  have growth (ht : 1<U.valuation z.t.fst) := d.octic_growth hc a k g ht
  exact ⟨h,octic_raw (secondV q) f U hu e z.s.fst z.t.fst z.c.fst w.d w.s w.t w.c
    h.1 hz rfl rfl rfl (second_octic_short q ho f U hu e b hz d a k g)
    (fun t=>⟨(growth t).1,(growth t).2.2.1⟩)⟩

#print axioms second_eight_band

end
end MultiplicationBudget.BReflection.Semilinear
