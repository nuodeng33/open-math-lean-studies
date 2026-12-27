import FirstPeakOddPlace31
import FirstPeakTenthFiniteTest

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
