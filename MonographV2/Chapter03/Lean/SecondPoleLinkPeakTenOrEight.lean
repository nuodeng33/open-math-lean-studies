import SecondPoleLinkPeakShiftMagnitude
import SecondPoleLinkPeakPlaces
import FirstPeakGrowth
import SecondPoleLinkPeakTenRows
import SecondPoleLinkPeakTenLinear
import SecondPoleLinkPeakTenCorners
import SecondPoleLinkPeakCount
import SecondPoleLinkPeakTenQuotient
import SecondPoleLinkPeakTenOdd
import FirstPeakPoleRows
import FirstPeakTenthQuarticExclude
import FirstPeakTenthVerticalEliminate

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
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Vertical
  (basis unbounded_product unbounded_shift no_finite)

/-- A quartic pole with both relative shifts bounded is excluded. The
constant ratio c/t² may specialize to zero, a finite unit or infinity. -/
theorem PeakData.ten_quartic_impossible (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a.fst=1)
    (sg : 15*red A w.d.fst^2-3*red A w.d.fst+4≠0) (t : 1<A.valuation w.t.fst)
    (s : A.valuation (w.t.fst⁻¹*w.s.fst)≤1)
    (r : A.valuation (w.t.fst⁻¹*w.r.snd)≤1) : False := by
  let v := A.valuation
  let z := w.t.fst⁻¹
  have n := v.pos_iff.mp (zero_lt_one.trans t)
  have hz : v z<1 := by rw [show z=w.t.fst⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ t
  let x := tenRescaled A w z
  let u := red A (y 29).snd
  let p := red A (peakParam y w)
  let Q := z^2*w.c.fst
  have unit : x.a=1 := by change red A w.a.fst=1;rw [ha,red_one]
  have hd : Tenth.Rescaled.signedHead u x p := h.ten_head hc ha
  have one : v 1≤1 := (map_one v).le
  have run (j l : K) (dj : v j≤1) (dl : v l≤1) (eq : l=j*Q) :
      Tenth.Rescaled.test u x p (red A j) (red A l) :=
    h.ten_rescaled hc (inv_mul_cancel₀ n) hz s r dj dl eq
  rcases le_or_gt (v Q) 1 with hq|hq
  · have f := run 1 Q one hq (one_mul _).symm
    rw [red_one] at f
    exact Tenth.Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inl rfl)
  have small : v Q⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hq
  have f := run Q⁻¹ 1 small.le one (inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans hq))).symm
  rw [red_one,(reads.of_lt small).2] at f
  exact Tenth.Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inr ⟨rfl,rfl⟩)

/-- At a constant pole first control c*x, then c*(u-2*t) and finally
specialize the full nine row system without any extra pole hypotheses. -/
theorem PeakData.ten_vertical_impossible (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a.fst=1)
    (sg : 15*red A w.d.fst^2-3*red A w.d.fst+4≠0)
    (hx : A.valuation w.x.fst≤1) (ht : A.valuation w.t.fst≤1)
    (hu : A.valuation w.u.fst≤1) (hs : A.valuation w.s.fst<1)
    (hr : A.valuation w.r.snd<1) (hp : A.valuation (peakParam y w)<1)
    (hc0 : 1<A.valuation w.c.fst) : False := by
  let v := A.valuation
  let q := tenStanding A w
  let σ := red A (y 29).snd
  let B := w.c.fst*w.x.fst
  let D := w.c.fst*(w.u.fst-2*w.t.fst)
  have nz {x : K} (p : 1<v x) : x≠0 := v.pos_iff.mp (zero_lt_one.trans p)
  have small {x : K} (p : 1<v x) : v x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ p
  have delta := h.ten_head hc ha
  dsimp only at delta
  rw [(reads.of_lt hp).2] at delta
  have head : basis σ q := delta
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have one : v 1≤1 := (map_one v).le
  have run (a b l k e : K) := h.ten_standing hc ha hx ht hu hs hr hp hc0
    (a:=a) (b:=b) (l:=l) (k:=k) (e:=e)
  have top : v B≤1 := by
    by_contra! big
    have p := run B⁻¹ 1 0 0 0 (small big).le one zero zero zero
      (inv_mul_cancel₀ (nz big)).symm (zero_mul _).symm (zero_mul _).symm
    rw [(reads.of_lt (small big)).2,red_zero,red_one] at p
    exact unbounded_product head rfl rfl rfl p
  have x0 : q.x=0 := by
    apply (red_vanish hx).mpr
    by_contra! unit
    have x := lt_mul_of_one_lt_left (zero_lt_one.trans_le unit) hc0
    exact top.not_gt ((unit.trans_lt x).trans_eq (map_mul v w.c.fst w.x.fst).symm)
  have bot : v D≤1 := by
    by_contra! big
    have m1 : v (D⁻¹*B)<1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le top).trans_lt (small big)
    have p := run 1 B D⁻¹ (D⁻¹*B) 1 one top (small big).le m1.le one
      (one_mul _).symm rfl (inv_mul_cancel₀ (nz big)).symm
    rw [red_one,(reads.of_lt (small big)).2,(reads.of_lt m1).2] at p
    exact unbounded_shift head rfl rfl rfl sg p
  have p := run 1 B 1 B D one top one top bot
    (one_mul _).symm (one_mul _).symm (one_mul _).symm
  rw [red_one] at p
  exact no_finite head rfl rfl rfl x0 p

#print axioms PeakData.ten_quartic_impossible
#print axioms PeakData.ten_vertical_impossible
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
local instance insidePeakTenLarge1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]

theorem PeakData.ten_shift_control (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (sg : 45*red A w.d.fst^2-30*red A w.d.fst+47≠0) :
    A.valuation w.s.fst≤max 1 (A.valuation w.t.fst) := by
  let v := A.valuation
  let Y := NormalB.target y
  let W := secW Y w
  let L := lOf Y (sectionT Y w)
  let p := peakParam y w
  let J := (peakDivision Y w).J
  by_contra! high
  obtain ⟨big,lt⟩ := max_lt_iff.mp high
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  obtain ⟨c,sq⟩ := h.ten_even hc big lt
  obtain ⟨hr,hw⟩ := (h.ten_pair hc).large big lt.le sq c
  have hg := (h.ten_five hc).large three big lt sq c hr (hr.trans_lt big)
  have sp : 0<v w.s.fst := zero_lt_one.trans big
  obtain ⟨_,_,_,_,wg,_⟩ := h.ten_grade hc
  have wb : v (W.coeff 2).fst≤1 := (wg 2).2
  have ht : v ((W.coeff 1).snd*w.s.fst+(W.coeff 2).fst*w.r.snd)<v w.s.fst :=
    v.map_add_lt (by rw [map_mul];exact mul_lt_of_lt_one_left sp hw)
      ((Ten.right wb hr).trans_lt big)
  have hd : v ((L.coeff 3).snd-p)<1 := (h.ten_three hc).large three big lt sq c hr ht
  have j : v (J.snd-p)<1 := by
    have e : J.snd-p=(L.coeff 3).snd-p-
        (W.coeff 2).fst*w.g.snd-(W.coeff 1).snd*w.f.fst := by
      obtain ⟨_,_,_,hf,hg,_⟩ := h.pure
      change (L.coeff 3).snd-((W.coeff 2).fst*w.g.snd+(W.coeff 2).snd*w.g.fst)-
        ((W.coeff 1).fst*w.f.snd+(W.coeff 1).snd*w.f.fst)-p=_
      rw [hf,hg]
      ring
    rw [e]
    exact v.map_sub_lt (v.map_sub_lt hd (by rw [map_mul];exact (mul_le_of_le_one_left zero_le wb).trans_lt hg))
      (by rw [map_mul];exact (mul_le_of_le_one_right zero_le h.f).trans_lt hw)
  apply Tenth.large_shift (h.ten_head hc ha) sg
  · have formula : (W.coeff 1).snd=3*w.b.snd-(y 29).snd := by
      have e : W.coeff 1=3*w.b-Y.coeff 29 :=
        (actual_second_H_constant (NormalB.target_top y) w).2.2.2.1
      rw [e,show Y.coeff 29=y 29 from peak_target_coeff y 29]
      change 3*w.b.snd+0*w.b.fst-(y 29).snd=_
      ring
    have q := reads.of_le h.b
    have k := (q.twice.add q).sub (reads.of_le h.second)
    rw [show 2*w.b.snd+w.b.snd-(y 29).snd=(W.coeff 1).snd by rw [formula];ring] at k
    have zero := k.2.symm.trans ((red_vanish hw.le).mpr hw)
    linear_combination 8*zero
  · exact (red_vanish h.g).mpr hg
  have z := h.ten_read_j hc
  dsimp only at z
  rw [ha,red_one] at z
  have e := z.sub (reads.of_le (h.ten_param hc))
  exact sub_eq_zero.mp (e.2.symm.trans ((red_vanish e.1).mpr j))

theorem PeakData.ten_control (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (sg : Tenth.Signs (red A w.d.fst) (red A w.x.fst)) :
    A.valuation w.t.fst≤1 ∧ A.valuation w.s.fst≤1 ∧ A.valuation w.r.snd≤1 := by
  let v := A.valuation
  let T := max 1 (v w.t.fst)
  have one : 1≤T := le_max_left _ _
  have t : v w.t.fst≤T := le_max_right _ _
  have s : v w.s.fst≤T := h.ten_shift_control hc ha sg.1
  have r : v w.r.snd≤T := by
    by_contra! hi
    obtain ⟨k,l⟩ := (h.ten_pair hc).constant one t s hi
    rcases le_or_gt (v w.t.fst) 1 with e|e
    · have f : T=1 := max_eq_left e
      rw [f] at k hi
      exact h.ten_linear hc ha e k l hi
    have f : T=v w.t.fst := max_eq_right e.le
    rw [f] at k hi
    have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
    exact (h.ten_five hc).linear three e l k h.g hi
  have ht : v w.t.fst≤1 := by
    by_contra! hi
    have f : T=v w.t.fst := max_eq_right hi.le
    have bound (x : K) (hx : v x≤T) : v (w.t.fst⁻¹*x)≤1 := by
      rw [map_mul,map_inv₀,inv_mul_le_iff₀ (zero_lt_one.trans hi),mul_one]
      exact hx.trans_eq f
    exact h.ten_quartic_impossible hc ha sg.2.1 hi (bound _ s) (bound _ r)
  have e : T=1 := max_eq_left ht
  exact ⟨ht,s.trans_eq e,r.trans_eq e⟩

#print axioms PeakData.ten_shift_control
#print axioms PeakData.ten_control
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
local instance insidePeakTenFinal1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

theorem PeakData.ten_compact [Algebra PencilField K] [CharZero (ResidueField A)]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (sg : Tenth.Signs (red A w.d.fst) (red A w.x.fst)) :
    leadingPoint (ResidueField A) := by
  obtain ⟨ht,hs,hr⟩ := h.ten_control hc ha sg
  obtain ⟨hx,hu⟩ := h.ten_quotient hc ha sg hs hr
  apply h.ten_matrix hc ha hx ht hu _ hs hr
  by_contra! pole
  obtain ⟨hp,hr'⟩ := (h.ten_pair hc).pole ht hs hr pole
  have r : A.valuation w.r.fst≤1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := h.pure
    rw [e,map_zero];exact zero_le
  have hs' := (red_vanish hs).mp (h.even.pole_rows hc ht hs r pole).1
  exact h.ten_vertical_impossible hc ha sg.2.1 hx ht hu hs' hr' hp pole

theorem peak_valuation {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (h : PeakData v y w) :
    PeakData v.valuationSubring.valuation y w := by
  have e := v.isEquiv_valuation_valuationSubring
  refine ⟨h.solve,h.pure,h.labels,fun j=>e.lt_one_iff_lt_one.mp (h.first j),
    e.le_one_iff_le_one.mp h.second,fun j k=>e.lt_one_iff_lt_one.mp (h.rest j k),
    e.le_one_iff_le_one.mp h.a,e.le_one_iff_le_one.mp h.b,e.le_one_iff_le_one.mp h.d,
    e.le_one_iff_le_one.mp h.f,e.le_one_iff_le_one.mp h.g,?_⟩
  exact h.direction.imp e.eq_one_iff_eq_one.mp
    (Or.imp e.eq_one_iff_eq_one.mp e.eq_one_iff_eq_one.mp)

#print axioms PeakData.ten_compact
#print axioms peak_valuation
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTenFinal2 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTenFinal3 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTenFinal4 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTenFinal5 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTenFinal6 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTenFinal7 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTenFinal8 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTenFinal9 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTenFinal10 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source


/-- Any odd prime of the tenth region produces a complete nonzero
direction at a prime of an odd-degree number field above 31. -/
theorem second_ten_at31 (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondTenPeak q) : At31 leadingPoint := by
  let v := secondV q
  let A := v.valuationSubring
  have e := v.isEquiv_valuation_valuationSubring
  have k := second_peak_center q
  have hc : CenteredAtZero A.valuation :=
    ⟨e.lt_one_iff_lt_one.mp k.small,fun a ha=>e.eq_one_iff_eq_one.mp (k.unit a ha)⟩
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨_,B,_,_,d,ha⟩ := second_peak_tenth q h
  exact second_ten_locate q ho ((peak_valuation v d).ten_compact hc ha
    (second_ten_all_signs q ho _ _))

#print axioms second_ten_at31

end
end MultiplicationBudget.BReflection.Semilinear
