import SecondPoleLinkPeakTenHead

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

def tenMap (f : R→+*S) : DualNumber R →ₐ[ℚ] DualNumber S :=
  rat (finiteDualScaleMap f 1)

theorem ten_prim (f : R→+*S) (x : R) : tenMap f (peakPrim x)=peakPrim (f x) := by
  apply TrivSqZeroExt.ext
  · rfl
  change 1*f 0=0
  rw [map_zero,mul_zero]

theorem ten_unit (f : R→+*S) : tenMap f (peakBi 1)=peakBi 1 := by
  apply TrivSqZeroExt.ext
  · exact map_zero f
  change 1*f 1=1
  rw [map_one,mul_one]

theorem ten_labels_map (f : R→+*S) (y : Fin 31→R) :
    tenMap f ∘ (peakPrim ∘ y)=peakPrim ∘ (f ∘ y) :=
  funext fun j=>ten_prim f (y j)

theorem ten_slots_map (f : R→+*S) (w : RowInput R) :
    mapInput (tenMap f) (peakFwd peakPrim w)=peakFwd peakPrim (peakFwd f w) := by
  simp only [mapInput,peakFwd,ten_prim]

def tenSystem (y : Fin 31→R) (w : RowInput R) :=
  Tenth.system (peakPrim ∘ y) (peakFwd peakPrim w) (peakBi 1)

theorem ten_system_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R) (w : RowInput R) :
    tenMap f ∘ tenSystem y w=tenSystem (f ∘ y) (peakFwd f w) := by
  have e := Tenth.system_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w) (peakBi 1)
  rw [ten_labels_map,ten_slots_map,ten_unit] at e
  exact e

end

theorem ten_transfer [Algebra ℚ A] [CharZero (ResidueField A)] {ι : Type}
    {s : ι→DualNumber A} {p : ι→DualNumber K} {q : ι→DualNumber (ResidueField A)}
    (up : tenMap A.subtype ∘ s=p)
    (down : tenMap (IsLocalRing.residue A) ∘ s=q) (h : p=0) : q=0 := by
  have hz : s=0 := by
    funext i
    have t := congrFun (up.trans h) i
    apply TrivSqZeroExt.ext
    · apply Subtype.ext
      exact congrArg TrivSqZeroExt.fst t
    apply Subtype.ext
    have r : (1:K)*A.subtype (s i).snd=0 := congrArg TrivSqZeroExt.snd t
    rwa [one_mul] at r
  rw [←down,hz]
  exact funext fun _=>map_zero _

def tenFull (w : RowInput (DualNumber K)) : RowInput K :=
  ⟨w.a.fst,w.b.snd,w.d.fst,w.f.fst,w.g.snd,w.x.fst,
    w.t.fst,w.u.fst,w.c.fst,w.s.fst,w.r.snd⟩

omit [CharZero K] in
theorem ten_odd (u : DualNumber K) (h : u.fst=0) : peakBi 1*peakPrim u.snd=u := by
  simpa only [div_one] using peak_read_odd 1 one_ne_zero u h

theorem PeakData.ten_system (h : PeakData A.valuation y w) :
    tenSystem (peakJetLabels y 1) (tenFull w)=0 := by
  have eq : Tenth.twist (peakFwd peakPrim (tenFull w)) (peakBi 1)=w := by
    obtain ⟨a,b,d,f,g,x,t,u,c,s,r⟩ := h.pure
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
  rw [tenSystem,Tenth.system,h.jet_labels 1 one_ne_zero,eq,h.solve]

#print axioms tenMap
#print axioms ten_prim
#print axioms ten_unit
#print axioms ten_labels_map
#print axioms ten_slots_map
#print axioms tenSystem
#print axioms ten_system_map
#print axioms ten_transfer
#print axioms tenFull
#print axioms ten_odd
#print axioms PeakData.ten_system

theorem PeakData.ten_matrix [Algebra PencilField K] [CharZero (ResidueField A)]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) (ha : w.a.fst=1)
    (hx : A.valuation w.x.fst≤1) (ht : A.valuation w.t.fst≤1)
    (hu : A.valuation w.u.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hs : A.valuation w.s.fst≤1) (hr : A.valuation w.r.snd≤1) :
    leadingPoint (ResidueField A) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨hb,hy⟩ := h.ten_labels (o:=1) (map_one A.valuation).ge
  let z := fun j=>liftTo A _ (hb j)
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      liftTo A _ hx,liftTo A _ ht,liftTo A _ hu,liftTo A _ hk,liftTo A _ hs,liftTo A _ hr⟩
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have dy : IsLocalRing.residue A ∘ z=Direction.single (red A (y 29).snd) := by
    rw [div_one] at hy
    rw [←hy]
    exact funext (fun j=>dd _ (hb j))
  have data := ten_transfer (ten_system_map A.subtype z q)
    (ten_system_map (IsLocalRing.residue A) z q) h.ten_system
  rw [dy] at data
  refine ⟨red A (y 29).snd,peakFwd (IsLocalRing.residue A) q,data,?_,?_⟩
  · change IsLocalRing.residue A (liftTo A _ h.a)=1
    rw [dd,ha,red_one]
  change red A (y 29).snd≠0 ∨ IsLocalRing.residue A (liftTo A _ h.b)≠0 ∨ IsLocalRing.residue A (liftTo A _ h.g)≠0
  rw [dd,dd]
  exact h.ten_live

#print axioms PeakData.ten_matrix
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

theorem ten_j_value {R : Type} [CommRing R] [Algebra ℚ R] (Y : R[X])
    (w : RowInput R) (p z : R) :
    piece true Y (vary (peakTenCut w) z) 0 p 0=(trial Y (vary w z) p).J := by
  let d := trial Y (vary (peakTenCut w) z) p
  change d.J-0*d.N=_
  rw [zero_mul,sub_zero]
  rfl

theorem PeakData.ten_j_up (h : PeakData A.valuation y w) :
    peakJetFamily true (peakJetLabels y 1) (tenJet w 1) 0 (peakParam y w) 1 0=
      (peakDivision (NormalB.target y) w).J := by
  have e : peakBi 1*peakPrim (peakParam y w)=peakEntry (NormalB.target y) w :=
    ten_odd _ h.entry_zero
  have hw : peakFwd peakPrim (tenJet w 1)=peakTenCut (peakFwd peakPrim (peakJetCoordinates w 1)) := rfl
  rw [peakJetFamily,Direction.family,h.jet_labels 1 one_ne_zero,hw,
    show (peakPrim (0:K))=0 from rfl,e,ten_j_value,peak_vary 1 one_ne_zero h.pure,
    peak_trial (NormalB.target_top y)]

theorem ten_j_down (q : RowInput K) (u p : K) (ht : q.t=0) (hc : q.c=0)
    (hs : q.s=0) (hr : q.r=0) :
    peakJetFamily true (Direction.single u) q 0 p 1 0=
      peakBi 1*peakPrim (Tenth.J q.a u q.b q.d p) := by
  let j := embed K
  let o := line K
  have ey : j ∘ Direction.single u=Direction.single (j u) := by
    funext i
    by_cases eq29 : i.val=29 <;> simp [Direction.single,eq29]
  have data : vary (mapInput (rat j) q) o=
      Tenth.Head.raw (Tenth.headWord q.a u q.b q.d q.f q.g p) := by
    simp [vary,Tenth.Head.raw,Tenth.headWord,mapInput,ht,hc,hs,hr,rat,j,o]
  change Direction.family true (j ∘ Direction.single u) (mapInput (rat j) q) 0 (j p) o 0=_
  rw [Direction.family,ey,square_label,data]
  change (Tenth.point q u p).J-0*(Tenth.point q u p).N=_
  rw [zero_mul,sub_zero]
  exact (Tenth.recover q u p).2.1

theorem PeakData.ten_read_j [Algebra PencilField K] [CharZero (ResidueField A)]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    let z := red A
    reads A (peakDivision (NormalB.target y) w).J.snd
      (Tenth.J (z w.a.fst) (z (y 29).snd) (z w.b.snd) (z w.d.fst) (z (peakParam y w))) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨hb,hy⟩ := h.ten_labels (o:=1) (map_one A.valuation).ge
  let t := fun j=>liftTo A _ (hb j)
  let p := liftTo A _ (h.ten_param hc)
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      0,0,0,0,0,0⟩
  let a := peakJetFamily true t q 0 p 1 0
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have ey : IsLocalRing.residue A ∘ t=Direction.single (red A (y 29).snd) := by
    rw [div_one] at hy
    rw [←hy]
    exact funext (fun j=>dd _ (hb j))
  have up : peakFwd A.subtype q=tenJet w 1 := by
    simp only [tenJet,peakTenCut,peakJetCoordinates,peakFwd,q,div_one]
    rfl
  have down : peakFwd (IsLocalRing.residue A) q=tenPoint A w 1 := by
    simp only [peakFwd,tenPoint,q,dd,div_one,map_zero]
  have top : (peakDivision (NormalB.target y) w).J.snd=A.subtype a.snd := by
    have v := peak_jet_transfer A.subtype true t q 0 p 1 0
    rw [up,map_zero] at v
    rw [←h.ten_j_up]
    change (peakJetFamily true (A.subtype ∘ t) (tenJet w 1) 0 (A.subtype p) 1 0).snd=_
    rw [v]
    exact one_mul _
  have bot : IsLocalRing.residue A a.snd=Tenth.J (red A w.a.fst) (red A (y 29).snd)
      (red A w.b.snd) (red A w.d.fst) (red A (peakParam y w)) := by
    have v := peak_jet_transfer (IsLocalRing.residue A) true t q 0 p 1 0
    rw [ey,down,map_zero,ten_j_down _ _ _ rfl rfl rfl rfl] at v
    have e := congrArg TrivSqZeroExt.snd v
    change 0*0+1*Tenth.J (red A w.a.fst) (red A (y 29).snd) (red A (w.b.snd/1))
      (red A w.d.fst) (IsLocalRing.residue A p)=1*IsLocalRing.residue A a.snd at e
    rw [zero_mul,zero_add,one_mul,one_mul,div_one,show IsLocalRing.residue A p=red A (peakParam y w)
      from dd _ _] at e
    exact e.symm
  dsimp only
  rw [top,←bot]
  exact read_scalar a.snd

#print axioms ten_j_value
#print axioms PeakData.ten_j_up
#print axioms ten_j_down
#print axioms PeakData.ten_read_j
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
