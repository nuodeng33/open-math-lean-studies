import SecondPoleLinkPeakJetCore
import FirstPeakTenthOrder
import FirstPeakScalar
import FirstPeakOddDirection31
import FirstPeakSixColumn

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

def peakTenCut {R : Type} [Zero R] (t : RowInput R) : RowInput R :=
  ⟨t.a,t.b,t.d,t.f,t.g,0,0,0,0,0,0⟩

theorem ten_cut_iff {R : Type} [CommRing R] [Algebra ℚ R]
    (mode : Bool) (Y : R[X]) (w : RowInput R) (a p z : R) :
    (∀ i : Fin 11, i.val≤1 → piece mode Y (vary (peakTenCut w) z) a p i=0) ↔
      (∀ i : Fin 11, i.val≤1 → piece mode Y (vary w z) a p i=0) := by
  rw [Tenth.top_iff,Tenth.top_iff]
  rfl

def tenJet (w : RowInput (DualNumber K)) (o : K) : RowInput K :=
  peakTenCut (peakJetCoordinates w o)

theorem PeakData.ten_jet (h : PeakData A.valuation y w) (mode : Bool) (a o : K)
    (ho : o≠0) (ea : if mode then a*w.x.fst=1 else a=w.x.fst) :
    ∀ i : Fin 11, i.val≤1 → peakJetFamily mode (peakJetLabels y o) (tenJet w o) a
      (peakParam y w/o) o i=0 := by
  have hw : peakFwd peakPrim (tenJet w o)=peakTenCut (peakFwd peakPrim (peakJetCoordinates w o)) := rfl
  unfold peakJetFamily Direction.family
  rw [hw,ten_cut_iff]
  exact fun i _=>h.jet_equations mode a o ho ea i

theorem ten_reduce (A : ValuationSubring K) [Algebra ℚ A] [CharZero (ResidueField A)]
    (mode : Bool) (y : Fin 31→A) (w : RowInput A) (x p : A) (b : K) (hb : b≠0)
    (i : Fin 11) (sol : peakJetFamily mode (A.subtype ∘ y) (peakFwd A.subtype w)
      (x:K) (p:K) b i=0) :
    peakJetFamily mode (IsLocalRing.residue A ∘ y) (peakFwd (IsLocalRing.residue A) w) (IsLocalRing.residue A x)
      (IsLocalRing.residue A p) 1 i=0 := by
  have sol := (peak_jet_transfer A.subtype mode y w x p b i).symm.trans sol
  let z := peakJetFamily mode y w x p 1 i
  have hz : z=0 := by
    apply TrivSqZeroExt.ext
    · apply Subtype.ext
      exact congrArg TrivSqZeroExt.fst sol
    apply Subtype.ext
    have hr : b*A.subtype z.snd=0 := congrArg TrivSqZeroExt.snd sol
    exact (mul_eq_zero.mp hr).resolve_left hb
  rw [peak_jet_transfer (IsLocalRing.residue A),show peakJetFamily mode y w x p 1 i=0 from hz,map_zero]

def tenPoint (A : ValuationSubring K) (w : RowInput (DualNumber K)) (o : K) :
    RowInput (ResidueField A) :=
  ⟨red A w.a.fst,red A (w.b.snd/o),red A w.d.fst,red A w.f.fst,red A (w.g.snd/o),
    0,0,0,0,0,0⟩

#print axioms peakTenCut
#print axioms ten_cut_iff
#print axioms tenJet
#print axioms PeakData.ten_jet
#print axioms ten_reduce
#print axioms tenPoint

omit [CharZero K] in
theorem ten_bound (big : 1≤A.valuation o) {x : K} (h : A.valuation x≤1) :
    A.valuation (x/o)≤1 := by
  rw [map_div₀,div_le_one₀ (zero_lt_one.trans_le big)]
  exact h.trans big

theorem PeakData.ten_labels (h : PeakData A.valuation y w) (big : 1≤A.valuation o) :
    (∀ j, A.valuation (peakJetLabels y o j)≤1) ∧
      red A ∘ peakJetLabels y o=Direction.single (red A ((y 29).snd/o)) := by
  have hp (j : Fin 31) (hj : j≠29) : A.valuation (peakJetLabels y o j)<1 := by
    unfold peakJetLabels
    split
    · exact h.first j
    rw [map_div₀,div_lt_one₀ (zero_lt_one.trans_le big)]
    exact (h.rest j hj).trans_le big
  constructor
  · intro j
    by_cases hj : j=29
    · subst j
      exact ten_bound big h.second
    exact (hp j hj).le
  funext j
  by_cases hj : j=29
  · subst j
    rfl
  have hj' : j.val≠29 := fun e=>hj (Fin.ext e)
  rw [Function.comp_apply,Direction.single,ite_eq_right hj']
  exact (red_vanish (hp j hj).le).mpr (hp j hj)

/-- Extract only the two leading equations. This works even if t,c,s or r is
unbounded in the chosen chart, since none of them occurs in these equations. -/
theorem PeakData.ten_limit [Algebra PencilField K] [CharZero (ResidueField A)]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (big : 1≤A.valuation o) (hp : A.valuation (peakParam y w/o)≤1)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x.fst=1 else e=w.x.fst) :
    Tenth.TopLimit mode (red A ((y 29).snd/o)) (tenPoint A w o) (red A e)
      (red A (peakParam y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨hb,hz⟩ := h.ten_labels big
  let z := fun j=>liftTo A _ (hb j)
  let a := liftTo A _ he
  let p := liftTo A _ hp
  let v : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ (ten_bound big h.b),liftTo A _ h.d,
      liftTo A _ h.f,liftTo A _ (ten_bound big h.g),0,0,0,0,0,0⟩
  have ho := A.valuation.ne_zero_iff.mp (zero_lt_one.trans_le big).ne'
  have dd (x : K) (hx : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x hx)=red A x := (red_of (liftTo A x hx)).symm
  have dy : IsLocalRing.residue A ∘ z=Direction.single (red A ((y 29).snd/o)) := by
    rw [←hz]
    exact funext (fun j=>dd _ (hb j))
  have dw : peakFwd (IsLocalRing.residue A) v=tenPoint A w o := by
    simp only [peakFwd,v,tenPoint,map_zero,dd]
  intro i hi
  have sol : peakJetFamily mode (A.subtype ∘ z) (peakFwd A.subtype v)
      (a:K) (p:K) o i=0 := h.ten_jet mode e o ho eq i hi
  have t := ten_reduce A mode z v a p o ho i sol
  rw [dy,dw,show IsLocalRing.residue A a=red A e from dd _ he,
    show IsLocalRing.residue A p=red A (peakParam y w/o) from dd _ hp] at t
  exact t

#print axioms ten_bound
#print axioms PeakData.ten_labels
#print axioms PeakData.ten_limit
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

theorem PeakData.ten_split (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (big : 1≤A.valuation o) (hp : A.valuation (peakParam y w/o)≤1) :
    let z := tenPoint A w o
    let u := red A ((y 29).snd/o)
    let p := red A (peakParam y w/o)
    let j := Tenth.J z.a u z.b z.d p
    let n := Tenth.N z.a u z.b z.d z.f z.g
    (A.valuation w.x.fst≤1 → n=red A w.x.fst*j ∧ p=red A w.x.fst*(-5*z.a*(3*u-8*z.b))) ∧
      (1<A.valuation w.x.fst → j=0 ∧ -5*z.a*(3*u-8*z.b)=0) := by
  dsimp only
  constructor
  · intro hx
    exact Tenth.profile (h.ten_limit hc big hp false w.x.fst hx rfl) rfl rfl rfl rfl
  intro hx
  have e : A.valuation w.x.fst⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have k := h.ten_limit hc big hp true w.x.fst⁻¹ e.le (inv_mul_cancel₀
    (A.valuation.pos_iff.mp (zero_lt_one.trans hx)))
  rw [(red_vanish e.le).mpr e] at k
  have s := Tenth.profile k rfl rfl rfl rfl
  simpa only [ite_true,zero_mul] using s

/-- Dividing by the putative large slot kills all three independent
coordinates. In the reciprocal chart its own coefficient in J is -1/2. -/
theorem PeakData.ten_param (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    A.valuation (peakParam y w)≤1 := by
  let p := peakParam y w
  let v := A.valuation
  by_contra! hp
  have pos : 0<v p := zero_lt_one.trans hp
  have nz : p≠0 := v.pos_iff.mp pos
  have hp1 : v (p/p)≤1 := by rw [div_self nz,map_one]
  have clear {x : K} (hx : v x≤1) : red A (x/p)=0 := by
    have he : v (x/p)<1 := by rw [map_div₀,div_lt_one₀ pos];exact hx.trans_lt hp
    exact (red_vanish he.le).mpr he
  have t := h.ten_split hc hp.le hp1
  dsimp only [tenPoint] at t
  change 1<v p at hp
  unfold p at nz
  rw [div_self nz,red_one,clear h.second,clear h.b] at t
  rcases le_or_gt (v w.x.fst) 1 with hx|hx
  · have e := (t.1 hx).2
    simp at e
  have e := (t.2 hx).1
  norm_num [Tenth.J] at e

theorem PeakData.ten_profile (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) :
    let z := red A
    let d := z w.d.fst
    let f := z w.f.fst
    let b := z w.b.snd
    let g := z w.g.snd
    let u := z (y 29).snd
    let p := z (peakParam y w)
    let j := Tenth.J 1 u b d p
    let n := Tenth.N 1 u b d f g
    (A.valuation w.x.fst≤1 → n=z w.x.fst*j ∧ p=z w.x.fst*(-5*(3*u-8*b))) ∧
      (1<A.valuation w.x.fst → j=0 ∧ -5*(3*u-8*b)=0) := by
  have s := h.ten_split hc (o:=1) (map_one _).ge (by rw [div_one];exact h.ten_param hc)
  simpa only [tenPoint,div_one,ha,red_one,mul_one] using s

omit [Algebra PencilField K] [CharZero (ResidueField A)] in
theorem PeakData.ten_live (h : PeakData A.valuation y w) :
    red A (y 29).snd≠0 ∨ red A w.b.snd≠0 ∨ red A w.g.snd≠0 := by
  have nz {x : K} (hx : A.valuation x=1) : red A x≠0 :=
    fun e=>((red_vanish hx.le).mp e).ne hx
  exact h.direction.imp nz (Or.imp nz nz)

theorem PeakData.ten_head (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) :
    let z := red A
    let d := z w.d.fst
    let f := z w.f.fst
    let b := z w.b.snd
    let g := z w.g.snd
    let u := z (y 29).snd
    let p := z (peakParam y w)
    Tenth.Head d f u (3*u-8*b) g p (Tenth.J 1 u b d p) (Tenth.N 1 u b d f g) := by
  let z := red A
  let d := z w.d.fst
  let f := z w.f.fst
  let b := z w.b.snd
  let g := z w.g.snd
  let u := z (y 29).snd
  let p := z (peakParam y w)
  let l := 3*u-8*b
  let j := Tenth.J 1 u b d p
  let n := Tenth.N 1 u b d f g
  have s := h.ten_profile hc ha
  refine ⟨?_,?_,?_,?_⟩
  · change u≠0 ∨ l≠0 ∨ g≠0
    by_contra! e
    have b0 : b=0 := by
      have el : 3*u-8*b=0 := e.2.1
      linear_combination (3*e.1-el)/8
    exact h.ten_live.elim (fun t=>t e.1) (fun t=>t.elim (fun a=>a b0) (fun a=>a e.2.2))
  · change 2*j+p=5*(u+(6*d-5)*l)
    unfold j l Tenth.J
    ring
  · change 6*n= -3*(10*d-1)*u-3*(30*d^2-50*d-3)*l-4*f*g
    unfold n l Tenth.N
    ring
  change p*j= -5*l*n
  rcases le_or_gt (A.valuation w.x.fst) 1 with t|t
  · obtain ⟨q,r⟩ := s.1 t
    change n=z w.x.fst*j at q
    change p=z w.x.fst*(-5*l) at r
    rw [q,r]
    ring
  obtain ⟨q,r⟩ := s.2 t
  change j=0 at q
  change -5*l=0 at r
  rw [r,q,mul_zero,zero_mul]

#print axioms PeakData.ten_split
#print axioms PeakData.ten_param
#print axioms PeakData.ten_profile
#print axioms PeakData.ten_live
#print axioms PeakData.ten_head
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
