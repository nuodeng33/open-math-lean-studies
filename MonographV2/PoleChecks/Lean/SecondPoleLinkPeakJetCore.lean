import SecondPoleLinkPeakTrial
import SecondPoleLinkPeakPlaces
import FirstPeakSixRead
import FirstPeakSixMixedLift
import FirstPeakScalar

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakJet (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    [Nontrivial R]

theorem peak_piece {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (h : rows Y w=0)
    (mode : Bool) (a : R) (ea : if mode then a*w.x=1 else a=w.x) :
    ∀ i, piece mode Y (peakStub w) a (peakEntry Y w) i=0 := by
  cases mode
  · change a=w.x at ea
    subst a
    rw [finite_zero]
    dsimp only
    rw [peak_trial hy]
    exact ⟨peak_seventh hy h,rfl,peak_projected h⟩
  intro i
  change (trial Y (peakStub w) (peakEntry Y w)).vector a i=0
  rw [peak_trial hy,peak_polar_vector hy h ea,Pi.zero_apply]

def peakBi (b : R) : DualNumber R := ⟨0,b⟩
def peakPrim (x : R) : DualNumber R := ⟨x,0⟩

def peakJetFamily (mode : Bool) (y : Fin 31→R) (w : RowInput R) (x p b : R) (i : Fin 11) :=
  family mode (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim x) (peakPrim p) (peakBi b) i

theorem peak_jet_transfer (f : R→+*S) (mode : Bool) (y : Fin 31→R) (w : RowInput R)
    (x p : R) (b : S) (i : Fin 11) :
    peakJetFamily mode (f ∘ y) (peakFwd f w) (f x) (f p) b i=
      finiteDualScaleMap f b (peakJetFamily mode y w x p 1 i) := by
  let φ := rat (finiteDualScaleMap f b)
  have e (z : R) : φ (peakPrim z)=peakPrim (f z) := by
    apply TrivSqZeroExt.ext
    · rfl
    change b*f 0=0
    rw [map_zero,mul_zero]
  have t : φ (peakBi 1)=peakBi b := by
    apply TrivSqZeroExt.ext
    · exact map_zero f
    change b*f 1=b
    rw [map_one,mul_one]
  have h : φ ∘ (peakPrim ∘ y)=peakPrim ∘ (f ∘ y) := funext (fun j=>e (y j))
  have u : mapInput φ (peakFwd peakPrim w)=peakFwd peakPrim (peakFwd f w) := by
    simp only [mapInput,peakFwd,e]
  have a := family_map φ mode (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim x) (peakPrim p) (peakBi 1) i
  rw [h,u,t,e,e] at a
  exact a

end

variable {K : Type} [Field K] [CharZero K] (A : ValuationSubring K)
    [Algebra ℚ A] [CharZero (ResidueField A)]

theorem peak_jet_reduce (mode : Bool) (y : Fin 31→A) (w : RowInput A)
    (x p : A) (b : K) (hb : b≠0)
    (sol : ∀ i, peakJetFamily mode (A.subtype ∘ y) (peakFwd A.subtype w)
      (x:K) (p:K) b i=0) (i : Fin 11) :
    peakJetFamily mode (IsLocalRing.residue A ∘ y) (peakFwd (IsLocalRing.residue A) w) (IsLocalRing.residue A x)
      (IsLocalRing.residue A p) 1 i=0 := by
  have e := (peak_jet_transfer A.subtype mode y w x p b i).symm.trans (sol i)
  let z := peakJetFamily mode y w x p 1 i
  have hz : z=0 := by
    apply TrivSqZeroExt.ext
    · apply Subtype.ext
      exact congrArg TrivSqZeroExt.fst e
    apply Subtype.ext
    have hr : b*A.subtype z.snd=0 := congrArg TrivSqZeroExt.snd e
    exact (mul_eq_zero.mp hr).resolve_left hb
  rw [peak_jet_transfer (IsLocalRing.residue A),show peakJetFamily mode y w x p 1 i=0 from hz,map_zero]

#print axioms peak_piece
#print axioms peakBi
#print axioms peakPrim
#print axioms peakJetFamily
#print axioms peak_jet_transfer
#print axioms peak_jet_reduce
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakJetActual (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

def peakJetLabels (y : Fin 31→DualNumber K) (o : K) (j : Fin 31) :=
  if j.val%2=0 then (y j).fst else (y j).snd/o

def peakJetCoordinates (w : RowInput (DualNumber K)) (o : K) : RowInput K :=
  ⟨w.a.fst,w.b.snd/o,w.d.fst,w.f.fst,w.g.snd/o,0,w.t.fst,0,w.c.fst,w.s.fst,w.r.snd/o⟩

def peakParam (y : Fin 31→DualNumber K) (w : RowInput (DualNumber K)) :=
  (peakEntry (NormalB.target y) w).snd

omit [CharZero K] in
theorem peak_read_even (a : DualNumber K) (e : a.snd=0) : peakPrim a.fst=a :=
  TrivSqZeroExt.ext rfl e.symm

omit [CharZero K] in
theorem peak_read_odd (o : K) (ho : o≠0) (a : DualNumber K) (e : a.fst=0) :
    peakBi o*peakPrim (a.snd/o)=a := by
  apply TrivSqZeroExt.ext
  · change 0*(a.snd/o)=_
    rw [zero_mul,e]
  change 0*0+o*(a.snd/o)=_
  rw [zero_mul,zero_add,mul_div_cancel₀ _ ho]

omit [CharZero K] in
theorem peak_vary (o : K) (ho : o≠0) (h : colors w) :
    vary (peakFwd peakPrim (peakJetCoordinates w o)) (peakBi o)=peakStub w := by
  obtain ⟨a,b,d,f,g,_,t,_,c,s,r⟩ := h
  apply rowInput_ext
  · exact peak_read_even _ a
  · exact peak_read_odd o ho _ b
  · exact peak_read_even _ d
  · exact peak_read_even _ f
  · exact peak_read_odd o ho _ g
  · rfl
  · exact peak_read_even _ t
  · rfl
  · exact peak_read_even _ c
  · exact peak_read_even _ s
  exact peak_read_odd o ho _ r

namespace PeakData
variable (h : PeakData v y w)
include h

theorem jet_labels (o : K) (ho : o≠0) :
    Direction.labels (peakPrim ∘ peakJetLabels y o) (peakBi o)=y := by
  funext j
  have s := h.labels j
  simp only [Direction.labels,peakJetLabels,Function.comp_apply]
  split
  · exact peak_read_even _ (by simpa only [ite_eq_left ‹j.val%2=0›] using s)
  exact peak_read_odd o ho _ (by simpa only [ite_eq_right ‹j.val%2≠0›] using s)

theorem entry_zero : (peakEntry (NormalB.target y) w).fst=0 := by
  let Y := NormalB.target y
  have hy : Centered Y 32 := NormalB.target_top y
  have h29 : (Y.coeff 29).fst=0 := by
    rw [show Y.coeff 29=y 29 from peak_target_coeff y 29]
    exact h.labels 29
  have h27 : (Y.coeff 27).fst=0 := by
    rw [show Y.coeff 27=y 27 from peak_target_coeff y 27]
    exact h.labels 27
  have he := (actual_second_H_constant hy w).2.2.2.2
  have ht := congrArg peakFst he
  simp only [map_add,map_sub,map_mul,map_ofNat] at ht
  change (3:K)*(hOf Y (sectionT Y w)).fst=120*w.a.fst*w.b.fst-
    45*(w.a.fst*(Y.coeff 29).fst+w.b.fst*(Y.coeff 30).fst)+
    16*(Y.coeff 30).fst*(Y.coeff 29).fst+(Y.coeff 27).fst at ht
  rw [h.pure.2.1,h29,h27] at ht
  have hx : (hOf Y (sectionT Y w)).fst=0 := by linear_combination ht/3
  change w.x.fst*(hOf Y (sectionT Y w)).fst=0
  rw [hx,mul_zero]

theorem jet_equations (mode : Bool) (a o : K) (ho : o≠0)
    (ea : if mode then a*w.x.fst=1 else a=w.x.fst) :
    ∀ i, peakJetFamily mode (peakJetLabels y o) (peakJetCoordinates w o) a
      (peakParam y w/o) o i=0 := by
  have hx := h.pure.2.2.2.2.2.1
  have e : if mode then peakPrim a*w.x=1 else peakPrim a=w.x := by
    cases mode
    · change a=w.x.fst at ea
      subst a
      exact peak_read_even _ hx
    change peakPrim a*w.x=1
    apply TrivSqZeroExt.ext
    · exact ea
    change a*w.x.snd+0*w.x.fst=0
    rw [hx,mul_zero,zero_mul,zero_add]
  have p : peakBi o*peakPrim (peakParam y w/o)=peakEntry (NormalB.target y) w :=
    peak_read_odd o ho _ h.entry_zero
  intro i
  rw [peakJetFamily,Direction.family,h.jet_labels o ho,peak_vary o ho h.pure,p]
  exact peak_piece (NormalB.target_top y) w h.solve mode _ e i

end PeakData

#print axioms peakJetLabels
#print axioms peakJetCoordinates
#print axioms peakParam
#print axioms peak_read_even
#print axioms peak_read_odd
#print axioms peak_vary
#print axioms PeakData.jet_labels
#print axioms PeakData.entry_zero
#print axioms PeakData.jet_equations
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakJetPack (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)} {o : K}

structure PeakScale (v : Valuation K Γ) (y : Fin 31→DualNumber K)
    (w : RowInput (DualNumber K)) (o : K) : Prop where
  big : 1≤v o
  p : v (peakParam y w/o)≤1
  r : v (w.r.snd/o)≤1
  active : v o=1 ∨ v (peakParam y w/o)=1 ∨ v (w.r.snd/o)=1

theorem peak_scale_exists (v : Valuation K Γ) (y : Fin 31→DualNumber K)
    (w : RowInput (DualNumber K)) : ∃ o, PeakScale v y w o := by
  let p := peakParam y w
  let r := w.r.snd
  obtain ⟨o,ho⟩ := peak_max3 v 1 p r
  rw [map_one] at ho
  have hi : 1≤v o := (le_max_left _ _).trans ((le_max_left _ _).trans ho.ge)
  have hp := zero_lt_one.trans_le hi
  refine ⟨o,hi,?_,?_,?_⟩
  · rw [map_div₀,div_le_one₀ hp]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans ho.ge)
  · rw [map_div₀,div_le_one₀ hp]
    exact (le_max_right _ _).trans ho.ge
  change v o=1 ∨ v (p/o)=1 ∨ v (r/o)=1
  rw [map_div₀,map_div₀,div_eq_one_iff_eq hp.ne',div_eq_one_iff_eq hp.ne']
  rcases max_choice (max 1 (v p)) (v r) with h|h
  · rcases max_choice 1 (v p) with e|e
    · exact Or.inl (ho.trans (h.trans e))
    exact Or.inr (Or.inl (ho.trans (h.trans e)).symm)
  exact Or.inr (Or.inr (ho.trans h).symm)

namespace PeakScale
variable (m : PeakScale v y w o)
include m

theorem bound {x : K} (h : v x≤1) : v (x/o)≤1 := by
  rw [map_div₀,div_le_one₀ (zero_lt_one.trans_le m.big)]
  exact h.trans m.big

theorem label (h : PeakData v y w) (j : Fin 31) : v (peakJetLabels y o j)≤1 := by
  unfold peakJetLabels
  split
  · exact (h.first j).le
  apply m.bound
  by_cases e : j=29
  · subst j
    exact h.second
  exact (h.rest j e).le

end PeakScale

variable (A : ValuationSubring K)

def peakResidual (w : RowInput (DualNumber K)) (o : K) : RowInput (ResidueField A) :=
  ⟨0,red A (w.b.snd/o),red A w.d.fst,red A w.f.fst,red A (w.g.snd/o),0,red A w.t.fst,0,
    red A w.c.fst,red A w.s.fst,red A (w.r.snd/o)⟩

variable {A}
theorem PeakScale.live (m : PeakScale A.valuation y w o) (h : PeakData A.valuation y w) :
    red A ((y 29).snd/o)≠0 ∨ (peakResidual A w o).b≠0 ∨ (peakResidual A w o).g≠0 ∨
      red A (peakParam y w/o)≠0 ∨ (peakResidual A w o).r≠0 := by
  have nz (x : K) (hx : A.valuation x=1) : red A x≠0 :=
    fun he=>((red_vanish hx.le).mp he).ne hx
  rcases m.active with k|k|k
  · have nonzero (z : K) (e : A.valuation z=1) : red A (z/o)≠0 := by
      apply nz
      rw [map_div₀,e,k,div_one]
    rcases h.direction with a|b|c
    · exact Or.inl (nonzero _ a)
    · exact Or.inr (Or.inl (nonzero _ b))
    exact Or.inr (Or.inr (Or.inl (nonzero _ c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (nz _ k))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (nz _ k))))

theorem PeakScale.red_labels (m : PeakScale A.valuation y w o) (h : PeakData A.valuation y w) :
    red A ∘ peakJetLabels y o=Direction.single (red A ((y 29).snd/o)) := by
  funext j
  by_cases hj : j=29
  · subst j
    rfl
  have hj' : j.val≠29 := fun e=>hj (Fin.ext e)
  rw [Function.comp_apply,Direction.single,ite_eq_right hj',red_vanish (m.label h j)]
  unfold peakJetLabels
  split
  · exact h.first j
  rw [map_div₀,div_lt_one₀ (zero_lt_one.trans_le m.big)]
  exact (h.rest j hj).trans_le m.big

#print axioms PeakScale
#print axioms peak_scale_exists
#print axioms PeakScale.bound
#print axioms PeakScale.label
#print axioms peakResidual
#print axioms PeakScale.live
#print axioms PeakScale.red_labels
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakJetLift (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

theorem PeakScale.jet_limit (m : PeakScale A.valuation y w o)
    (h : PeakData A.valuation y w) [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x.fst=1 else e=w.x.fst) :
    Direction.limit mode (red A ((y 29).snd/o)) (peakResidual A w o)
      (red A e) (red A (peakParam y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hs : A.valuation w.s.fst≤1 :=
    (h.even.low_integral hc ht (Or.inr (Or.inl hf))).1
  let z := fun j=>liftTo A _ (m.label h j)
  let b := liftTo A _ (m.bound h.b)
  let g := liftTo A _ (m.bound h.g)
  let p := liftTo A _ m.p
  let r := liftTo A _ m.r
  let a := liftTo A _ he
  let v : RowInput A :=
    ⟨liftTo A _ h.a,b,liftTo A _ h.d,liftTo A _ h.f,g,0,
      liftTo A _ ht,0,liftTo A _ hk,liftTo A _ hs,r⟩
  have ho := A.valuation.ne_zero_iff.mp (zero_lt_one.trans_le m.big).ne'
  have sol (i : Fin 11) : peakJetFamily mode (A.subtype ∘ z) (peakFwd A.subtype v)
      (a:K) (p:K) o i=0 := h.jet_equations mode e o ho eq i
  have dd (x : K) (hx : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x hx)=red A x := (red_of (liftTo A x hx)).symm
  have hz : IsLocalRing.residue A ∘ z=Direction.single (red A ((y 29).snd/o)) := by
    rw [←m.red_labels h]
    exact funext (fun j=>dd _ (m.label h j))
  have hw : peakFwd (IsLocalRing.residue A) v=peakResidual A w o := by
    dsimp only [peakFwd,v,b,g,r,peakResidual]
    simp only [map_zero,dd,(red_vanish h.a).mpr ha]
  intro i
  have t := peak_jet_reduce A mode z v a p o ho sol i
  rw [hz,hw,show IsLocalRing.residue A a=red A e from dd _ he,
    show IsLocalRing.residue A p=red A (peakParam y w/o) from dd _ m.p] at t
  exact t

#print axioms PeakScale.jet_limit
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
