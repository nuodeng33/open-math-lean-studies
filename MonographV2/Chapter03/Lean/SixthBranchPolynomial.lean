import SixthBranchRows
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.PowerSeries.Substitution

/-! The twelfth variable of a chart polynomial is the physical Z.
One and the same polynomial is used to produce a formal solution,
to test an arbitrary field-valued point, and to bound the integral
points after adjoining the unit part of Z. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly
open RatJet RatJet.Sixth RatJet.Sixth.Solution MvPolynomial
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
variable {K R A B : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]

abbrev Block (K : Type) [CommRing K] := Column (MvPolynomial (Fin 12) K)

def fill {T : Type} (x : Column T) (z : T) : Fin 12 → T := Fin.lastCases z x

theorem fill_map {S T : Type} (f : S → T) (x : Column S) (z : S) :
    f ∘ fill x z=fill (f ∘ x) (f z) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp [fill]

def atPoint (p : Block K) (g : K →+* A) (x : Column A) (z : A) : Column A :=
  fun i => eval₂Hom g (fill x z) (p i)

theorem atPoint_map (p : Block K) (g : K →+* A) (h : A →+* B)
    (x : Column A) (z : A) (i : Fin 11) :
    h (atPoint p g x z i)=atPoint p (h.comp g) (h ∘ x) (h z) i := by
  unfold atPoint
  rw [map_eval₂Hom]
  exact eval₂Hom_congr rfl (fill_map h x z) rfl

def atZero (p : Block K) : Column (MvPolynomial (Fin 11) K) := atPoint p C X 0

def expand (p : Block K) : Family K :=
  atPoint p (C.comp PowerSeries.C) X (C PowerSeries.X)

def head (p : Block K) (g : K →+* A) (δ : A) : Block A :=
  atPoint p (C.comp g) (X ∘ Fin.castSucc) (C δ * X 11)

theorem expand_zero (p : Block K) (i : Fin 11) :
    MvPolynomial.map PowerSeries.constantCoeff (expand p i)=atZero p i := by
  unfold expand atZero
  rw [atPoint_map]
  have h : (MvPolynomial.map PowerSeries.constantCoeff).comp
      ((C : K⟦X⟧ →+* MvPolynomial (Fin 11) K⟦X⟧).comp PowerSeries.C) = C := by
    ext t
    simp
  rw [h,show (MvPolynomial.map PowerSeries.constantCoeff) ∘
      (X : Fin 11 → MvPolynomial (Fin 11) K⟦X⟧) = X by funext j;rw [Function.comp_apply,map_X]]
  simp

theorem expand_eval (p : Block K) (x : Column K⟦X⟧) (i : Fin 11) :
    eval x (expand p i)=atPoint p PowerSeries.C x PowerSeries.X i := by
  unfold expand
  rw [atPoint_map]
  have h : (eval x).comp (C.comp (PowerSeries.C : K →+* K⟦X⟧)) = PowerSeries.C := by
    ext t
    simp
  rw [h,show (eval x) ∘ X=x by funext j;rw [Function.comp_apply,eval_X],eval_C]

theorem head_eval (p : Block K) (g : K →+* A) (δ : A) (x : Column A) (c : A) (i : Fin 11) :
    eval (fill x c) (head p g δ i)=atPoint p g x (δ*c) i := by
  unfold head
  rw [atPoint_map]
  have h : (eval (fill x c)).comp (C.comp g)=g := by ext t;simp
  have e : (eval (fill x c)) ∘ (X ∘ Fin.castSucc)=x := by
    funext j
    simp [fill]
  rw [h,e,map_mul,eval_C,eval_X]
  rfl

theorem head_zero (p : Block K) (g : K →+* A) (h : A →+* B) (δ : A) (zero : h δ=0)
    (i : Fin 11) : MvPolynomial.map h (head p g δ i)=
      rename Fin.castSucc (MvPolynomial.map (h.comp g) (atZero p i)) := by
  unfold head atZero
  change _ = (rename Fin.castSucc).toRingHom (MvPolynomial.map (h.comp g) (atPoint p C X 0 i))
  rw [atPoint_map,atPoint_map,atPoint_map]
  have const : (MvPolynomial.map h).comp ((C : A →+* MvPolynomial (Fin 12) A).comp g) =
      (rename Fin.castSucc).toRingHom.comp
        ((MvPolynomial.map (h.comp g)).comp (C : K →+* MvPolynomial (Fin 11) K)) := by
    ext t
    simp
  have vars : (MvPolynomial.map h) ∘ ((X : Fin 12 → MvPolynomial (Fin 12) A) ∘ Fin.castSucc) =
      (rename Fin.castSucc).toRingHom ∘ (MvPolynomial.map (h.comp g) ∘
        (X : Fin 11 → MvPolynomial (Fin 11) K)) := by
    funext j
    simp
  rw [const,vars]
  simp [zero]

variable [CharZero K]

def Starts (p : Block K) (D : Data) (b : ℕ → K) :=
  ∀ i, atZero p i=initial b (D.row i)

theorem Starts.formal {p : Block K} {D : Data} {b : ℕ → K} (h : Starts p D b) :
    Specializes (expand p) D b := fun i => (expand_zero p i).trans (h i)

theorem initial_map {L : Type} [Field L] [CharZero L] (g : K →+* L) (b : ℕ → K) (r : RP) :
    MvPolynomial.map g (initial b r)=initial (g ∘ b) r := by
  let f := MvPolynomial.map (σ:=Fin 11) g
  let a : MvPolynomial (Fin 11) K →ₐ[ℚ] MvPolynomial (Fin 11) L :=
    {f with commutes' := f.map_rat_algebraMap}
  have h : a ∘ (C ∘ b)=C ∘ (g ∘ b) := funext fun j => map_C _ _
  have e : a ∘ X=X := funext fun j => map_X _ _
  unfold initial
  exact (evalR_naturality 42 a _ r).trans (by rw [pack_map,h,e])

#print axioms atPoint_map
#print axioms expand_zero
#print axioms expand_eval
#print axioms head_eval
#print axioms head_zero
#print axioms Starts.formal
#print axioms initial_map
end
end MF25.ReflectionSixthPacket.Lift.Poly
