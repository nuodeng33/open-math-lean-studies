import FirstPeakOddPlace31
import FirstPeakTenthLift
import FirstPeakCompact

/-! The square-zero system and transport across field embeddings use only algebra, independently of the valuation estimates needed to produce its input. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {R S : Type} [CommRing R] [CommRing S]
def twist (w : RowInput R) (z : R) : RowInput R :=
  ⟨w.a,z*w.b,w.d,w.f,z*w.g,w.x,w.t,w.u,w.c,w.s,z*w.r⟩

theorem twist_map [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (w : RowInput R) (z : R) :
    mapInput φ (twist w z)=twist (mapInput φ w) (φ z) := by simp [twist,mapInput]

def system [Algebra ℚ R] (y : Fin 31 → R) (w : RowInput R) (z : R) :=
  rows (NormalB.target (labels y z)) (twist w z)

variable [Algebra ℚ R] [Algebra ℚ S]

theorem system_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R)
    (w : RowInput R) (z : R) :
    φ ∘ system y w z=system (φ ∘ y) (mapInput φ w) (φ z) := by
  have h := rows_map φ (NormalB.target_top (labels y z)) (twist w z)
  rw [labels_map,twist_map] at h
  exact h

def familyPoly (y : Fin 31 → R) (w : RowInput R) : Fin 11 → R[X] :=
  system (C ∘ y) (mapInput (rat C) w) X

theorem specialize [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (e : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R) (i : Fin 11) :
    φ (familyPoly y w i)=system (ψ ∘ y) (mapInput (rat ψ) w) (φ X) i := by
  let f := rat φ
  have a : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,e]
  have b : f ∘ (C ∘ y)=ψ ∘ y := funext fun i => e (y i)
  have z := system_map f (C ∘ y) (mapInput (rat C) w) X
  rw [a,b] at z
  exact congrFun z i

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Witness (u : K) (w : RowInput K) :=
  let φ := algebraMap K (DualNumber K)
  system (φ ∘ single u) (mapInput (rat φ) w) (DualNumber.eps : DualNumber K)=0

#print axioms system_map
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {F E : Type} [Field F] [Field E]

def extension (φ : F →+* E) : DualNumber F →+* DualNumber E where
  toFun z := ⟨φ z.fst,φ z.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' u v := by
    ext
    · exact map_add φ u.fst v.fst
    exact map_add φ u.snd v.snd
  map_mul' u v := by
    ext
    · change φ (u.fst*v.fst)=φ u.fst*φ v.fst
      rw [map_mul]
    change φ (u.fst*v.snd+u.snd*v.fst)=φ u.fst*φ v.snd+φ u.snd*φ v.fst
    rw [map_add,map_mul,map_mul]

theorem extension_injective (φ : F →+* E) : Function.Injective (extension φ) := by
  intro x y h
  ext
  · exact φ.injective (congrArg (fun z : DualNumber E => z.fst) h)
  exact φ.injective (congrArg (fun z : DualNumber E => z.snd) h)

variable [CharZero F] [CharZero E]
local instance extRat (D : Type) [Field D] [CharZero D] :
    Algebra ℚ (DualNumber D) := secondDualRatAlgebra _

theorem pullback (φ : F →+* E) (u : F) (w : RowInput F)
    (h : Witness (φ u) (mapInput (rat φ) w)) : Witness u w := by
  let j := algebraMap F (DualNumber F)
  let k := algebraMap E (DualNumber E)
  let ψ := rat (extension φ)
  have e (x : F) : ψ (j x)=k (φ x) := by
    change (⟨φ x,φ 0⟩ : DualNumber E)=⟨φ x,0⟩
    rw [map_zero]
  have t : ψ (DualNumber.eps : DualNumber F)=DualNumber.eps := by
    change (⟨φ 0,φ 1⟩ : DualNumber E)=⟨0,1⟩
    rw [map_zero,map_one]
  have x : mapInput ψ (mapInput (rat j) w)=mapInput (rat k) (mapInput (rat φ) w) := by
    apply vec_inj
    rw [natural_vec,natural_vec,natural_vec,natural_vec]
    funext i
    exact e _
  have y : ψ ∘ (j ∘ single u)=k ∘ single (φ u) := by
    funext i
    simp only [Function.comp_apply,e]
    by_cases a : i.val=29 <;> simp [single,a]
  have b := system_map ψ (j ∘ single u) (mapInput (rat j) w) (DualNumber.eps : DualNumber F)
  change system (k ∘ single (φ u)) (mapInput (rat k) (mapInput (rat φ) w))
    (DualNumber.eps : DualNumber E)=0 at h
  rw [t,x,y,h] at b
  unfold Witness
  funext i
  apply extension_injective φ
  change ψ (system (j ∘ single u) (mapInput (rat j) w) DualNumber.eps i)=ψ 0
  rw [map_zero]
  exact congrFun b i

#print axioms extension_injective
#print axioms pullback
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Specialization of the full square-zero system to an odd number field, including a nonzero direction and the normalized leading even coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare IsLocalRing
open Tail PencilTwist
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 55000

def leadingPoint (E : Type) [Field E] [CharZero E] :=
  ∃ (y : E) (w : RowInput E), Tenth.Witness y w ∧ w.a=1 ∧
    (y≠0 ∨ w.b≠0 ∨ w.g≠0)

namespace Tenth
open MF25.ReflectionSixthPacket Source Direction

abbrev Slots31 := Option (Fin 11)
abbrev Labels31 := MvPolynomial Slots31 ℚ

def coordinates {E : Type} (y : E) (w : RowInput E) : Slots31 → E
  | none => y
  | some i => FreeRows.vec w i

def formal31 (i : Fin 11) : Labels31[X] :=
  familyPoly (single (MvPolynomial.X none)) (FreeRows.input (MvPolynomial.X ∘ some)) i

def equations31 : Unit ⊕ Fin 11 × Bool → Labels31
  | .inl _ => MvPolynomial.X (some 0)-1
  | .inr (i,b) => (formal31 i).coeff (if b then 1 else 0)

variable {E : Type} [Field E] [CharZero E]
local instance : Algebra ℚ (DualNumber E) := secondDualRatAlgebra _

theorem formal31_read (x : Slots31 → E) (i : Fin 11) :
    jet (MvPolynomial.aeval x (R:=ℚ)).toRingHom (formal31 i)=
      let j := algebraMap E (DualNumber E)
      system (j ∘ single (x none)) (mapInput (rat j) (FreeRows.input (x ∘ some)))
        (DualNumber.eps : DualNumber E) i := by
  let j := algebraMap E (DualNumber E)
  let f := (MvPolynomial.aeval x (R:=ℚ)).toRingHom
  let g := j.comp f
  have e (i : Slots31) : g (MvPolynomial.X i)=j (x i) := by
    change j (MvPolynomial.aeval x (MvPolynomial.X i : Labels31))=_
    rw [MvPolynomial.aeval_X]
  have y : g ∘ single (MvPolynomial.X none)=j ∘ single (x none) := by
    funext k
    by_cases h : k.val=29 <;> simp [single,h,e]
  have z : mapInput (rat g) (FreeRows.input (MvPolynomial.X ∘ some))=
      mapInput (rat j) (FreeRows.input (x ∘ some)) := by
    apply vec_inj
    rw [natural_vec,natural_vec]
    funext k
    rw [Function.comp_apply,Function.comp_apply,vec_input,vec_input]
    exact e _
  change jet f (familyPoly (single (MvPolynomial.X none))
    (FreeRows.input (MvPolynomial.X ∘ some)) i)=_
  rw [specialize (jet f) g (jet_const f),Direction.jet_X,y,z]

theorem equations31_iff (x : Slots31 → E) :
    (∀ i, MvPolynomial.aeval x (equations31 i)=0) ↔
    x (some 0)=1 ∧ Witness (x none) (FreeRows.input (x ∘ some)) := by
  let f := (MvPolynomial.aeval x (R:=ℚ)).toRingHom
  have eq (i : Fin 11) :
      jet f (formal31 i)=0 ↔ MvPolynomial.aeval x (equations31 (.inr (i,false)))=0 ∧
        MvPolynomial.aeval x (equations31 (.inr (i,true)))=0 := by
    constructor
    · intro h
      have a := congrArg (fun u : DualNumber E => u.fst) h
      have b := congrArg (fun u : DualNumber E => u.snd) h
      change (Polynomial.map f (formal31 i)).coeff 0=0 at a
      change (Polynomial.map f (formal31 i)).coeff 1=0 at b
      rw [coeff_map] at a b
      exact ⟨a,b⟩
    rintro ⟨a,b⟩
    ext
    · change (Polynomial.map f (formal31 i)).coeff 0=0
      rw [coeff_map]
      exact a
    change (Polynomial.map f (formal31 i)).coeff 1=0
    rw [coeff_map]
    exact b
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa only [equations31,map_sub,map_one,MvPolynomial.aeval_X,sub_eq_zero]
        using h (.inl ())
    unfold Witness
    funext i
    exact (formal31_read x i).symm.trans ((eq i).mpr ⟨h _,h _⟩)
  rintro ⟨a,b⟩ (u|⟨i,v⟩)
  · simp only [equations31,map_sub,map_one,MvPolynomial.aeval_X,a,sub_self]
  have e := (eq i).mp ((formal31_read x i).trans (congrFun b i))
  cases v
  · exact e.1
  exact e.2

theorem odd_direction (q : FirstPlaces) (hf : Odd (firstInertia q))
    (h : leadingPoint (peakK q)) : At31 leadingPoint := by
  obtain ⟨y,w,t,ha,hz⟩ := h
  let z := coordinates y w
  have e : ∀ i, MvPolynomial.aeval z (equations31 i)=0 := (equations31_iff z).mpr ⟨ha,t⟩
  obtain ⟨j,hj,hz'⟩ : ∃ j : Slots31, (j=none ∨ j=some 1 ∨ j=some 4) ∧ z j≠0 := by
    rcases hz with s|s|s
    · exact ⟨none,.inl rfl,s⟩
    · exact ⟨some 1,.inr (.inl rfl),s⟩
    exact ⟨some 4,.inr (.inr rfl),s⟩
  have g : ∀ _ : Unit, MvPolynomial.aeval z (MvPolynomial.X j : Labels31)≠0 := by
    intro _
    rwa [MvPolynomial.aeval_X]
  obtain ⟨hy,ho⟩ := odd_labels q hf
  obtain ⟨p,hp,hd,x,hx,hg⟩ := specialize_independent_labels (peakY q) hy ho equations31
    (fun _ : Unit => MvPolynomial.X j) z e g
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  have hq : x j≠0 := by simpa only [MvPolynomial.aeval_X] using hg ()
  obtain ⟨b,r⟩ := (equations31_iff x).mp hx
  apply locate31 (AdjoinRoot p) hd
  refine ⟨x none,FreeRows.input (x ∘ some),r,b,?_⟩
  rcases hj with rfl|rfl|rfl
  · exact .inl hq
  · exact .inr (.inl hq)
  exact .inr (.inr hq)

#print axioms formal31_read
#print axioms equations31_iff
#print axioms odd_direction
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
