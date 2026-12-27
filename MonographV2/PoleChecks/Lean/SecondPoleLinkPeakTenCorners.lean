import SecondPoleLinkPeakTenIdentities
import FirstPeakTenthQuarticLift
import FirstPeakTenthVerticalLift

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

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def tenQuartic (y : Fin 31→R) (w : RowInput R) (p z a b : R) :=
  Tenth.Rescaled.family (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim p)
    (peakPrim z) (peakPrim a) (peakPrim b) (peakBi 1)

def tenVertical (y : Fin 31→R) (w : RowInput R) (p z a b l k e : R) :=
  Tenth.Vertical.family (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim p)
    (peakPrim z) (peakPrim a) (peakPrim b) (peakPrim l) (peakPrim k) (peakPrim e) (peakBi 1)

theorem ten_quartic_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R) (w : RowInput R)
    (p z a b : R) :
    tenMap f ∘ tenQuartic y w p z a b=tenQuartic (f ∘ y) (peakFwd f w)
      (f p) (f z) (f a) (f b) := by
  have h := Tenth.Rescaled.family_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim p) (peakPrim z) (peakPrim a) (peakPrim b) (peakBi 1)
  rw [ten_labels_map,ten_slots_map,ten_unit,ten_prim,ten_prim,ten_prim,ten_prim] at h
  exact h

theorem ten_vertical_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R) (w : RowInput R)
    (p z a b l k e : R) :
    tenMap f ∘ tenVertical y w p z a b l k e=tenVertical (f ∘ y) (peakFwd f w)
      (f p) (f z) (f a) (f b) (f l) (f k) (f e) := by
  have h := Tenth.Vertical.family_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim p) (peakPrim z) (peakPrim a) (peakPrim b) (peakPrim l)
    (peakPrim k) (peakPrim e) (peakBi 1)
  simp only [ten_labels_map,ten_slots_map,ten_unit,ten_prim] at h
  exact h

end

def tenQuarticInput (w : RowInput (DualNumber K)) (z : K) : RowInput K :=
  ⟨w.a.fst,w.b.snd,w.d.fst,w.f.fst,w.g.snd,0,0,0,0,z*w.s.fst,z*w.r.snd⟩

open PolarFinite (tenEntry tenStub)
omit [CharZero K] in
theorem ten_twist (w : RowInput (DualNumber K)) (hw : colors w) :
    Tenth.twist (peakFwd peakPrim (tenFull w)) (peakBi 1)=w := by
  obtain ⟨a,b,d,f,g,x,t,u,c,s,r⟩ := hw
  apply rowInput_ext
  · exact peak_read_even _ a
  · exact ten_odd _ b
  · exact peak_read_even _ d
  · exact peak_read_even _ f
  · exact ten_odd _ g
  · exact peak_read_even _ x
  · exact peak_read_even _ t
  · exact peak_read_even _ u
  · exact peak_read_even _ c
  · exact peak_read_even _ s
  exact ten_odd _ r

theorem PeakData.ten_entry (h : PeakData A.valuation y w) :
    peakBi 1*peakPrim (peakParam y w)=tenEntry (NormalB.target y) w :=
  (ten_odd _ h.entry_zero).trans (peak_forced_entry (NormalB.target_top y) w)

theorem PeakData.ten_quartic (h : PeakData A.valuation y w) {z a b : K}
    (ht : z*w.t.fst=1) (hb : b=a*(z^2*w.c.fst)) :
    tenQuartic (peakJetLabels y 1) (tenQuarticInput w z) (peakParam y w) z a b=0 := by
  obtain ⟨ha,hu,hd,hf,hg,_,ht',_,hc,hs,hr⟩ := h.pure
  let j := TrivSqZeroExt.inlHom K K
  have twist : Tenth.twist (peakFwd peakPrim (tenQuarticInput w z)) (peakBi 1)=
      tenStub w 0 0 (peakPrim z*w.s) (peakPrim z*w.r) := by
    apply rowInput_ext
    · exact peak_read_even _ ha
    · exact ten_odd _ hu
    · exact peak_read_even _ hd
    · exact peak_read_even _ hf
    · exact ten_odd _ hg
    · rfl
    · rfl
    · rfl
    · rfl
    · change j (z*w.s.fst)=j z*w.s
      rw [map_mul,show j w.s.fst=w.s from peak_read_even _ hs]
    change peakBi 1*j (z*w.r.snd)=j z*w.r
    rw [map_mul,mul_left_comm,show peakBi 1*j w.r.snd=w.r from ten_odd _ hr]
  rw [tenQuartic,Tenth.Rescaled.family,h.jet_labels 1 one_ne_zero,twist,h.ten_entry]
  apply PolarFinite.ten_quartic (NormalB.target_top y) h.solve
  · change j z*w.t=1
    rw [←show j w.t.fst=w.t from peak_read_even _ ht',←map_mul,ht,map_one]
  change j b=j a*(j z^2*w.c)
  rw [hb,map_mul,map_mul,map_pow,show j w.c.fst=w.c from peak_read_even _ hc]

/-- The vertical output uses the original row only through the cleared
trial and its x-coordinate. Erase c before substituting a dual ring. -/
theorem ten_vertical_clear {R : Type} [CommRing R] [Algebra ℚ R] (Y : R[X])
    (w : RowInput R) (p z a b l k e : R) :
    Tenth.Vertical.equations Y {w with c:=0} p z a b l k e=
    Tenth.Vertical.equations Y w p z a b l k e := by
  simp only [Tenth.Vertical.equations,Tenth.Vertical.assemble,Tenth.Vertical.finish,PolarLayer.drift]

set_option maxHeartbeats 300000 in
theorem PeakData.ten_vertical (h : PeakData A.valuation y w)
    {z a b l k e : K} (hz : z*w.c.fst=1) (hb : b=a*(w.c.fst*w.x.fst))
    (hk : k=l*(w.c.fst*w.x.fst)) (he : e=l*(w.c.fst*(w.u.fst-2*w.t.fst))) :
    tenVertical (peakJetLabels y 1) {(tenFull w) with c:=0} (peakParam y w) z a b l k e=0 := by
  obtain ⟨_,_,_,_,_,hx,ht,hu,hc,_,_⟩ := h.pure
  let j := TrivSqZeroExt.inlHom K K
  have twist : Tenth.twist (peakFwd peakPrim {(tenFull w) with c:=0}) (peakBi 1)=
      {w with c:=0} :=
    congrArg (fun d=>{d with c:=0}) (ten_twist w h.pure)
  have c : j w.c.fst=w.c := peak_read_even _ hc
  have x : j w.x.fst=w.x := peak_read_even _ hx
  have t : j w.t.fst=w.t := peak_read_even _ ht
  have u : j w.u.fst=w.u := peak_read_even _ hu
  have p : j z*w.c=1 := by rw [←c,←map_mul,hz,map_one]
  have q : j b=j a*(w.c*w.x) := by rw [hb,map_mul,map_mul,c,x]
  have r : j k=j l*(w.c*w.x) := by rw [hk,map_mul,map_mul,c,x]
  have s : j e=j l*(w.c*(w.u-2*w.t)) := by
    rw [he,map_mul,map_mul,map_sub,map_mul,map_ofNat,c,u,t]
  have actual := PolarFinite.ten_vertical (w:=w) (NormalB.target_top y) h.solve p q r s
  rw [tenVertical,Tenth.Vertical.family,h.jet_labels 1 one_ne_zero,twist,h.ten_entry,ten_vertical_clear]
  exact actual

#print axioms tenQuartic
#print axioms tenVertical
#print axioms ten_vertical_clear
#print axioms ten_quartic_map
#print axioms ten_vertical_map
#print axioms tenQuarticInput
#print axioms ten_twist
#print axioms PeakData.ten_entry
#print axioms PeakData.ten_quartic
#print axioms PeakData.ten_vertical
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
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]

def tenRescaled (A : ValuationSubring K) (w : RowInput (DualNumber K)) (z : K) :
    RowInput (ResidueField A) :=
  ⟨red A w.a.fst,red A w.b.snd,red A w.d.fst,red A w.f.fst,red A w.g.snd,
    0,0,0,0,red A (z*w.s.fst),red A (z*w.r.snd)⟩

theorem PeakData.ten_rescaled (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    {z a b : K} (ht : z*w.t.fst=1) (hz : A.valuation z<1)
    (hs : A.valuation (z*w.s.fst)≤1) (hr : A.valuation (z*w.r.snd)≤1)
    (da : A.valuation a≤1) (db : A.valuation b≤1) (hb : b=a*(z^2*w.c.fst)) :
    Tenth.Rescaled.test (red A (y 29).snd) (tenRescaled A w z)
      (red A (peakParam y w)) (red A a) (red A b) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hp := h.ten_param hc
  obtain ⟨t,up,down⟩ := h.ten_label_lift
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      0,0,0,0,liftTo A _ hs,liftTo A _ hr⟩
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have dw : peakFwd (IsLocalRing.residue A) q=tenRescaled A w z := by
    simp only [peakFwd,tenRescaled,q,dd,map_zero]
  have s : tenQuartic (A.subtype ∘ t) (peakFwd A.subtype q) (peakParam y w) z a b=0 :=
    by rw [up];exact h.ten_quartic ht hb
  have r := ten_transfer
    (ten_quartic_map A.subtype t q (liftTo A _ hp) (liftTo A _ hz.le) (liftTo A _ da) (liftTo A _ db))
    (ten_quartic_map (IsLocalRing.residue A) t q (liftTo A _ hp) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db)) s
  rw [down,dw,dd,dd,dd,dd,(red_vanish hz.le).mpr hz] at r
  exact r

def tenStanding (A : ValuationSubring K) (w : RowInput (DualNumber K)) :
    RowInput (ResidueField A) :=
  ⟨1,red A w.b.snd,red A w.d.fst,red A w.f.fst,red A w.g.snd,
    red A w.x.fst,red A w.t.fst,red A w.u.fst,0,0,0⟩

theorem PeakData.ten_standing (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (hx : A.valuation w.x.fst≤1)
    (ht : A.valuation w.t.fst≤1) (hu : A.valuation w.u.fst≤1)
    (hs : A.valuation w.s.fst<1) (hr : A.valuation w.r.snd<1)
    (hp : A.valuation (peakParam y w)<1) (hc0 : 1<A.valuation w.c.fst)
    {a b l k e : K} (da : A.valuation a≤1) (db : A.valuation b≤1)
    (dl : A.valuation l≤1) (dk : A.valuation k≤1) (de : A.valuation e≤1)
    (b0 : b=a*(w.c.fst*w.x.fst)) (k0 : k=l*(w.c.fst*w.x.fst))
    (e0 : e=l*(w.c.fst*(w.u.fst-2*w.t.fst))) :
    Tenth.Vertical.test (red A (y 29).snd) (tenStanding A w)
      (red A a) (red A b) (red A l) (red A k) (red A e) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hz : A.valuation w.c.fst⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hc0
  have hz' := inv_mul_cancel₀ (A.valuation.pos_iff.mp (zero_lt_one.trans hc0))
  obtain ⟨t,up,down⟩ := h.ten_label_lift
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      liftTo A _ hx,liftTo A _ ht,liftTo A _ hu,0,liftTo A _ hs.le,liftTo A _ hr.le⟩
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have dw : peakFwd (IsLocalRing.residue A) q=tenStanding A w := by
    simp only [peakFwd,tenStanding,q,dd,map_zero,ha,red_one,
      (red_vanish hs.le).mpr hs,(red_vanish hr.le).mpr hr]
  have s : tenVertical (A.subtype ∘ t) (peakFwd A.subtype q) (peakParam y w)
      w.c.fst⁻¹ a b l k e=0 := by rw [up];exact h.ten_vertical hz' b0 k0 e0
  have r := ten_transfer
    (ten_vertical_map A.subtype t q (liftTo A _ hp.le) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db) (liftTo A _ dl) (liftTo A _ dk) (liftTo A _ de))
    (ten_vertical_map (IsLocalRing.residue A) t q (liftTo A _ hp.le) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db) (liftTo A _ dl) (liftTo A _ dk) (liftTo A _ de)) s
  rw [down,dw,dd,dd,dd,dd,dd,dd,dd,(red_vanish hp.le).mpr hp,(red_vanish hz.le).mpr hz] at r
  exact r

#print axioms tenRescaled
#print axioms PeakData.ten_rescaled
#print axioms tenStanding
#print axioms PeakData.ten_standing
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
