import FirstPeakSixFamily
import FirstPeakEntry
import FirstPeakSixScale

/-! The two directional systems hold for the original ordered model, with no bound on the quotient constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R : Type} [CommRing R] [Algebra ℚ R]
    {Y : R[X]} {w : RowInput R} {a p : R}

def Low (d : Division R) :=
  ∀ i : ℕ, i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3 → d.projected i=0

omit [Algebra ℚ R] in
theorem low_vector (d : Division R) (e : R) :
    Low d ↔ ∀ i : Fin 11, 4 ≤ i.val → d.vector e i=0 := by
  have a : d.ninth=d.projected 9-d.A*d.projected 11 := rfl
  have b : d.seventh=d.projected 7-d.A*d.ninth-d.B*d.projected 10-
    d.V.coeff 4*d.projected 11 := rfl
  constructor
  · intro h i hi
    have t : d.ninth=0 := by rw [a,h 9 (by decide),h 11 (by decide),mul_zero,sub_zero]
    have s : d.seventh=0 := by
      rw [b,h 7 (by decide),t,h 10 (by decide),h 11 (by decide),mul_zero,mul_zero,
        mul_zero,sub_zero,sub_zero,sub_zero]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact h 11 (by decide)
    · exact h 10 (by decide)
    · exact t
    · exact s
    · exact h 6 (by decide)
    · exact h 5 (by decide)
    exact h 3 (by decide)
  intro h i hi
  have u : d.projected 11=0 := h 4 (by decide)
  have v : d.projected 10=0 := h 5 (by decide)
  have t : d.ninth=0 := h 6 (by decide)
  have s : d.seventh=0 := h 7 (by decide)
  rw [b,t,v,u,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero,sub_zero] at s
  rw [a,u,mul_zero,sub_zero] at t
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · exact t
  · exact s
  · exact h 8 (by decide)
  · exact h 9 (by decide)
  exact h 10 (by decide)

theorem finite_zero :
    (∀ i, piece false Y w a p i=0) ↔
    let d := trial Y w p
    d.N=a*d.J ∧ p=a*d.H ∧ Low d := by
  let d := trial Y w p
  have q : piece false Y w a p 0=d.N-a*d.J := by
    change (1-a)*(d.J-0*d.N)-(d.J-1*d.N)=_
    ring
  have r : piece false Y w a p 1=p-a*d.H := by
    change (1-a)*(d.H-0*p)-(d.H-1*p)=_
    ring
  have u (i : Fin 11) (hi : 4 ≤ i.val) : piece false Y w a p i=d.vector 0 i := by
    change (if i.val≤1 then _ else if 4 ≤ i.val then equations Y w 0 p i else 0)=_
    rw [ite_eq_right (by omega),ite_eq_left hi]
    rfl
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (q.symm.trans (h 0)),sub_eq_zero.mp (r.symm.trans (h 1)),
      (low_vector d 0).mpr fun i hi => (u i hi).symm.trans (h i)⟩
  rintro ⟨m,n,o⟩ i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ 4 ≤ i.val by omega) with rfl|rfl|rfl|rfl|hi
  · exact q.trans (sub_eq_zero.mpr m)
  · exact r.trans (sub_eq_zero.mpr n)
  · rfl
  · rfl
  exact (u i hi).trans ((low_vector d 0).mp o i hi)

theorem low_of_piece {polar : Bool} (h : ∀ i, piece polar Y w a p i=0) :
    Low (trial Y w p) := by
  cases polar
  · exact (finite_zero.mp h).2.2
  exact (low_vector (trial Y w p) a).mpr (fun i _ => h i)

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {B : K[X]} {y : RowInput K}

theorem actual (h : Model v B y) (hf : y.f≠0) (polar : Bool) (a : K)
    (eq : if polar then a*y.x=1 else a=y.x) :
    ∀ i, piece polar B (stub y y.t y.c y.s y.r) a (entry B y) i=0 := by
  cases polar
  · change a=y.x at eq
    subst a
    rw [finite_zero]
    have e : y.x*Constant.J B y-Constant.N B y=0 :=
      (Constant.seventh_identity h.center y).symm.trans (congrFun h.solve 0)
    refine ⟨?_,?_,h.actual_projection⟩
    · rw [trial,original_prefix h.center]
      exact (sub_eq_zero.mp e).symm
    rw [trial,original_prefix h.center]
    exact (sectionT_ok h.center y).P11
  change a*y.x=1 at eq
  have answer := ((Constant.original_iff h.center (Chart.attach B y) hf eq).mp ⟨h.solve,rfl⟩).1
  have k := (equations_iff h.center y eq (entry B y)).mpr answer
  exact fun i => congrFun k i

#print axioms low_vector
#print axioms finite_zero
#print axioms low_of_piece
#print axioms actual
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The two signs of one actual solution imply a simultaneous square-zero solution over the original residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (polar : Bool) (y : Fin 31 → R) (w : RowInput R) (a p : R)

def liftFamily (i : Fin 11) : R[X] :=
  family polar (C ∘ y) (mapInput (rat C) w) (C a) (C p) X i

theorem universal [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S) (h : ∀ t, φ (C t)=ψ t)
    (i : Fin 11) :
    φ (liftFamily polar y w a p i)=family polar (ψ ∘ y) (mapInput (rat ψ) w)
      (ψ a) (ψ p) (φ X) i := by
  let f := rat φ
  have e : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,h]
  have y' : f ∘ (C ∘ y)=ψ ∘ y := funext fun j => h (y j)
  change f (family polar (C ∘ y) (mapInput (rat C) w) (C a) (C p) X i)=_
  rw [←family_map,y',e,show f (C a)=ψ a from h a,show f (C p)=ψ p from h p]
  rfl

theorem specialization [Nontrivial R] (z : R) (i : Fin 11) :
    (liftFamily polar y w a p i).eval z=family polar y w a p z i := by
  have e := universal polar y w a p (evalRingHom z) (RingHom.id R) (fun t => eval_C) i
  rw [show (evalRingHom z) X=z from eval_X] at e
  exact e

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

def toDual (A : ValuationSubring K) : A →+* DualNumber (ResidueField A) :=
  (algebraMap (ResidueField A) (DualNumber (ResidueField A))).comp (residue A)

theorem collapse (mode : Bool) (u : Fin 31 → A) (v : RowInput A) (x e z : A)
    (hn : z≠0) (hz : A.valuation z<1)
    (f : ∀ i, family mode (A.subtype ∘ u) (mapInput (rat A.subtype) v)
      (x:K) (e:K) (z:K) i=0) (i : Fin 11) :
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
    exact (h z).trans (f i)
  have n : (liftFamily mode u v x e i).eval (-z)=0 := by
    apply Subtype.ext
    have g := h (-z)
    change _=family mode (A.subtype ∘ u) (mapInput (rat A.subtype) v)
      (x:K) (e:K) (-(z:K)) i at g
    rw [signed,f,mul_zero] at g
    exact g
  have k0 : residue A z=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact hz
  have g := opposite (residue A) _ z hn k0 p n
  rw [universal mode u v x e (jet (residue A)) (toDual A) (jet_const _),jet_X] at g
  exact g

#print axioms universal
#print axioms specialization
#print axioms collapse
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The five candidate odd labels are measured against a common maximal nonzero value. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K} (m : Scale A.valuation Y w o)
include m

theorem sizes : A.valuation (Y.coeff 29/o)≤1 ∧ A.valuation (w.b/o)≤1 ∧
    A.valuation (w.g/o)≤1 ∧ A.valuation (entry Y w/o)≤1 ∧ A.valuation (w.r/o)≤1 := by
  have p := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  have e := m.largest.ge
  simp only [max_le_iff] at e
  simp only [map_div₀,div_le_one₀ p]
  exact e

theorem active :
    red A (Y.coeff 29/o)≠0 ∨ red A (w.b/o)≠0 ∨ red A (w.g/o)≠0 ∨
    red A (entry Y w/o)≠0 ∨ red A (w.r/o)≠0 := by
  obtain ⟨a,b,c,d,r⟩ := sizes m
  by_contra! z
  rw [red_vanish a,red_vanish b,red_vanish c,red_vanish d,red_vanish r] at z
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

def lifted (h : Model A.valuation Y w) (m : Scale A.valuation Y w o) (j : Fin 31) :=
  liftTo A _ (label_bound m h j)

def single {E : Type} [Zero E] (x : E) (j : Fin 31) := if j.val=29 then x else 0

theorem lifted_up : NormalB.target (labels (A.subtype ∘ lifted h m) o)=Y := by
  have e : labels (A.subtype ∘ lifted h m) o = fun j : Fin 31 => Y.coeff j.val := by
    funext j
    by_cases u : j.val%2=0
    · rw [labels,ite_eq_left u]
      change (if j.val%2=0 then Y.coeff j.val else Y.coeff j.val/o)=_
      rw [ite_eq_left u]
    rw [labels,ite_eq_right u]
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

#print axioms sizes
#print axioms active
#print axioms lifted_up
#print axioms lifted_down
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
