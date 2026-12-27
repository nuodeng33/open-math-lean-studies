import FirstPeakSixRead
import FirstPeakTenthIntegral

/-! Apply the paired sign argument only to divisibility slots zero and one. It is valid for every pair of low poles. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {R : Type} [CommRing R] [Algebra ℚ R]

def TopEquations (mode : Bool) (d : Division R) (a p : R) :=
  if mode then d.J=a*d.N ∧ d.H=a*p else d.N=a*d.J ∧ p=a*d.H

theorem top_iff (mode : Bool) (Y : R[X]) (w : RowInput R) (a p : R) :
    (∀ i : Fin 11, i.val≤1 → piece mode Y w a p i=0) ↔
      TopEquations mode (trial Y w p) a p := by
  let d := trial Y w p
  have reduce : (∀ i : Fin 11, i.val≤1 → piece mode Y w a p i=0) ↔
      piece mode Y w a p 0=0 ∧ piece mode Y w a p 1=0 := by
    constructor
    · exact fun h => ⟨h 0 (by decide),h 1 (by decide)⟩
    rintro ⟨j,k⟩ i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact j
    exact k
  rw [reduce]
  cases mode
  · have q : piece false Y w a p 0=d.N-a*d.J := by
      change (1-a)*(d.J-0*d.N)-(d.J-1*d.N)=_
      ring
    have r : piece false Y w a p 1=p-a*d.H := by
      change (1-a)*(d.H-0*p)-(d.H-1*p)=_
      ring
    rw [q,r,sub_eq_zero,sub_eq_zero]
    rfl
  change d.J-a*d.N=0 ∧ d.H-a*p=0 ↔ d.J=a*d.N ∧ d.H=a*p
  rw [sub_eq_zero,sub_eq_zero]

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

theorem actual_top (h : Model A.valuation Y w) (mode : Bool) (a : K)
    (eq : if mode then a*w.x=1 else a=w.x) :
    ∀ i : Fin 11, i.val≤1 → piece mode Y (stub w 0 0 0 0) a (entry Y w) i=0 := by
  rw [top_iff,trial,original_prefix h.center]
  have k := (sectionT_ok h.center w).P11
  have t : w.x*Constant.J Y w=Constant.N Y w :=
    sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))
  cases mode
  · change a=w.x at eq
    subst a
    exact ⟨t.symm,k⟩
  change a*w.x=1 at eq
  change Constant.J Y w=a*Constant.N Y w ∧ hOf Y (sectionT Y w)=a*entry Y w
  rw [←t,entry,k,←mul_assoc,←mul_assoc,eq,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

variable [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

theorem collapse_single (mode : Bool) (u : Fin 31 → A) (v : RowInput A) (x e z : A)
    (hn : z≠0) (hz : A.valuation z<1)
    (i : Fin 11) (f : family mode (A.subtype ∘ u) (mapInput (rat A.subtype) v)
      (x:K) (e:K) (z:K) i=0) :
    family mode (toDual A ∘ u) (mapInput (rat (toDual A)) v) (toDual A x)
      (toDual A e) (DualNumber.eps : DualNumber (ResidueField A)) i=0 := by
  let k := rat A.subtype
  have h (t : A) :
      k ((liftFamily mode u v x e i).eval t)=
        family mode (A.subtype ∘ u) (mapInput k v) (x:K) (e:K) (t:K) i := by
    rw [specialization,←family_map]
    rfl
  have p : (liftFamily mode u v x e i).eval z=0 := by
    apply Subtype.ext
    exact (h z).trans f
  have n : (liftFamily mode u v x e i).eval (-z)=0 := by
    apply Subtype.ext
    have g := h (-z)
    change _=family mode (A.subtype ∘ u) (mapInput (rat A.subtype) v)
      (x:K) (e:K) (-(z:K)) i at g
    rw [Direction.signed,f,mul_zero] at g
    exact g
  have k0 : residue A z=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact hz
  have g := opposite (residue A) _ z hn k0 p n
  rw [universal mode u v x e (jet (residue A)) (toDual A) (jet_const _),Direction.jet_X] at g
  exact g

#print axioms top_iff
#print axioms actual_top
#print axioms collapse_single
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Specialize the odd direction on the exact two highest equations. No assumption on the quartic or the constant is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o)
include m
theorem sizes : A.valuation (Y.coeff 29/o)≤1 ∧ A.valuation (w.b/o)≤1 ∧
    A.valuation (w.g/o)≤1 ∧ A.valuation (entry Y w/o)≤1 := by
  have p := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  have e := m.largest.ge
  simp only [max_le_iff] at e
  simp only [map_div₀,div_le_one₀ p]
  exact e

theorem active :
    red A (Y.coeff 29/o)≠0 ∨ red A (w.b/o)≠0 ∨ red A (w.g/o)≠0 ∨
    red A (entry Y w/o)≠0 := by
  obtain ⟨a,b,c,d⟩ := sizes m
  by_contra! z
  rw [red_vanish a,red_vanish b,red_vanish c,red_vanish d] at z
  have p := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  simp only [map_div₀,div_lt_one₀ p] at z
  exact m.largest.le.not_gt (by
    simp only [max_lt_iff]
    exact z)

variable (h : Model A.valuation Y w)
include h

theorem label_bound (j : Fin 31) :
    A.valuation (if j.val%2=0 then Y.coeff j.val else Y.coeff j.val/o)≤1 := by
  split
  · exact (h.small j).le
  by_cases e : j.val=29
  · rw [e]
    exact (sizes m).1
  have l := m.lower j (by omega) e
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz))).mpr l.le

def lifted (h : Model A.valuation Y w) (m : Active A Y w o) (j : Fin 31) :=
  liftTo A _ (label_bound m h j)


theorem lifted_up : NormalB.target (labels (A.subtype ∘ lifted h m) o)=Y := by
  have e : labels (A.subtype ∘ lifted h m) o = fun j : Fin 31 => Y.coeff j.val := by
    funext j
    by_cases u : j.val%2=0
    · rw [Direction.labels,ite_eq_left u]
      change (if j.val%2=0 then Y.coeff j.val else Y.coeff j.val/o)=_
      rw [ite_eq_left u]
    rw [Direction.labels,ite_eq_right u]
    change o*(if j.val%2=0 then Y.coeff j.val else Y.coeff j.val/o)=_
    rw [ite_eq_right u,mul_div_cancel₀ _ m.nz]
  rw [e]
  exact NormalB.centered_series h.center

theorem lifted_down : residue A ∘ lifted h m=single (red A (Y.coeff 29/o)) := by
  funext j
  rw [Function.comp_apply,←red_of,single]
  change red A (if j.val%2=0 then Y.coeff j.val else Y.coeff j.val/o)=_
  by_cases u : j.val=29
  · rw [ite_eq_left u,u,ite_eq_right (by decide)]
  rw [ite_eq_right u,red_vanish (label_bound m h j)]
  split
  · exact h.small _
  rw [map_div₀]
  exact (div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz))).mpr
    (m.lower j (by omega) u)


local instance dualRat (E : Type) [Field E] [CharZero E] :
    Algebra ℚ (DualNumber E) := secondDualRatAlgebra _

def pointed (A : ValuationSubring K) (w : RowInput K) (o : K) : RowInput (ResidueField A) :=
  ⟨red A w.a,red A (w.b/o),red A w.d,red A w.f,red A (w.g/o),0,0,0,0,0,0⟩

def TopLimit {E : Type} [Field E] [CharZero E] (mode : Bool) (u : E)
    (w : RowInput E) (a p : E) :=
  let j := algebraMap E (DualNumber E)
  ∀ i : Fin 11, i.val≤1 → family mode (j ∘ single u)
      (mapInput (rat j) w) (j a) (j p) (DualNumber.eps : DualNumber E) i=0

theorem lift_high [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x=1 else e=w.x) :
    TopLimit mode (red A (Y.coeff 29/o)) (pointed A w o) (red A e) (red A (entry Y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,b,g,p⟩ := sizes m
  let z := liftTo A o m.small.le
  let a := liftTo A e he
  let u := liftTo A (entry Y w/o) p
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ g,0,0,0,0,0,0⟩
  have up : vary (mapInput (rat A.subtype) v) (z:K)=stub w 0 0 0 0 := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,A.subtype 0,0,A.subtype 0,
      A.subtype 0,o*A.subtype 0⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero,mul_zero]
    rfl
  have un : z≠0 := fun k => m.nz (congrArg (fun t : A => (t:K)) k)
  have sol (i : Fin 11) (hi : i.val≤1) : family mode (A.subtype ∘ lifted h m)
      (mapInput (rat A.subtype) v) (a:K) (u:K) (z:K) i=0 := by
    rw [Direction.family,show NormalB.target (labels (A.subtype ∘ lifted h m) (z:K))=Y from
      lifted_up m h,up,show (z:K)*(u:K)=entry Y w from mul_div_cancel₀ _ m.nz]
    exact actual_top h mode e eq i hi
  let j := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  have dd (k : K) (q : A.valuation k≤1) : toDual A (liftTo A k q)=j (red A k) :=
    congrArg j (red_of (liftTo A k q)).symm
  have down : mapInput (rat (toDual A)) v=mapInput (rat j) (pointed A w o) := by
    change (⟨toDual A (liftTo A w.a h.a),toDual A (liftTo A _ b),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      toDual A (liftTo A _ g),toDual A 0,toDual A 0,toDual A 0,
      toDual A 0,toDual A 0,toDual A 0⟩ : RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,map_zero,mapInput,pointed]
    rfl
  have y : toDual A ∘ lifted h m=j ∘ single (red A (Y.coeff 29/o)) := by
    rw [←lifted_down m h]
    rfl
  dsimp only [TopLimit]
  intro i hi
  have r := collapse_single mode _ _ a u z un m.small i (sol i hi)
  rw [y,down,show toDual A a=j (red A e) from dd _ he,
    show toDual A u=j (red A (entry Y w/o)) from dd _ p] at r
  exact r

#print axioms sizes
#print axioms active
#print axioms lift_high
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
