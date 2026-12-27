import SixthBranchQuadratic
import SixthBranchJet

/-! Direct finite sampling of the exact monic-division source. A
quadratic-algebra map carries the formal square root to Z²ω, where
ω² is the fourth rescaled variable. This permits coefficient tests
without constructing all terms of the unscaled source polynomial. -/
namespace MF25.ReflectionSixthPacket.Source.Sample
open MultiplicationBudget MultiplicationBudget.BRowBridge Lift Lift.Poly Lift.Poly.Weighted
open scoped QuadraticAlgebra
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
variable {A R : Type} [CommRing A] [CommRing R]

def swap (u : A) (v w : R) (φ : A →+* R) (e : φ u=w^2*v) :
    QuadraticAlgebra A u 0 →+* QuadraticAlgebra R v 0 where
  toFun x := ⟨φ x.re,w*φ x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp; ring
  map_mul' := by intro x y; ext <;> simp [e] <;> ring

theorem swap_constant (u : A) (v w : R) (φ : A →+* R) (e : φ u=w^2*v) (a : A) :
    swap u v w φ e (algebraMap A (QuadraticAlgebra A u 0) a) =
      algebraMap R (QuadraticAlgebra R v 0) (φ a) := by
  change QuadraticAlgebra.mk (φ a) (w*φ 0)=QuadraticAlgebra.mk (φ a) 0
  rw [map_zero,mul_zero]

section
variable [Nontrivial A] [Algebra ℚ A] [Algebra ℚ R]

theorem natural (φ : A →+* R) (m : AffineB.Labels A)
    (x : Column A) (Z o : A) (i : Fin 11) :
    φ (generic m x Z o i)=generic (φ ∘ m) (φ ∘ x) (φ Z) (φ o) i := by
  let f : A →ₐ[ℚ] R := {φ with commutes' := φ.map_rat_algebraMap}
  have a : φ ∘ labels m Z o (x 10)=labels (φ ∘ m) (φ Z) (φ o) (φ (x 10)) := by
    funext j
    unfold labels
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have b : mapInput f (inputs x o)=inputs (φ ∘ x) (φ o) := by
    dsimp only [inputs,mapInput,Function.comp_apply]
    simp only [map_mul,map_zero,map_one,map_add,f.commutes]
    repeat' constructor
  have h := equations_map f (NormalB.target_top (labels m Z o (x 10))) (inputs x o)
    (x 5) (o*x 7) i
  rw [NormalB.target_map,b,map_mul] at h
  change equations (NormalB.target (φ ∘ labels m Z o (x 10))) (inputs (φ ∘ x) (φ o))
    (φ (x 5)) (φ o*φ (x 7)) i=φ (generic m x Z o i) at h
  rw [a] at h
  exact h.symm

end

open MvPolynomial
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ R]

def localRow (m : AffineB.Labels K) (f : B K →+* R) (v w : R) :=
  let l := algebraMap R (QuadraticAlgebra R v 0)
  generic ((l.comp (f.comp C)) ∘ m) (l ∘ f ∘ X ∘ Fin.castSucc)
    (l (f (X 11))) (QuadraticAlgebra.mk 0 w)

theorem transport (m : AffineB.Labels K) (f : B K →+* R) (v w : R)
    (e : f (X 4)=w^2*v) (i : Fin 11) :
    localRow m f v w i=swap (X 4) v w f e (both m i) := by
  let φ := swap (X 4) v w f e
  let l := algebraMap R (QuadraticAlgebra R v 0)
  have a : φ ∘ ((liftC.comp C) ∘ m)=(l.comp (f.comp C)) ∘ m :=
    funext fun j => swap_constant _ _ _ _ e _
  have b : φ ∘ (liftC ∘ X ∘ Fin.castSucc)=l ∘ f ∘ X ∘ Fin.castSucc :=
    funext fun j => swap_constant _ _ _ _ e _
  have c : φ (liftC (X 11))=l (f (X 11)) := swap_constant _ _ _ _ e _
  have d : φ qO=QuadraticAlgebra.mk 0 w := by
    change QuadraticAlgebra.mk (f 0) (w*f 1)=_
    rw [map_zero,map_one,mul_one]
  change _=φ (both m i)
  rw [both,natural,a,b,c,d]
  rfl

def read (g : Fin 11 → QuadraticAlgebra (Polynomial (Plane K)) (Polynomial.C (X 4)) 0)
    (i : Fin 11) (n : ℕ) : Plane K :=
  if i.val=5 ∨ i.val=8 then (g i).re.coeff n else (g i).im.coeff (n+2)

theorem read_value (m : AffineB.Labels K) (f : B K →+* Polynomial (Plane K))
    (e : f (X 4)=Polynomial.X^4*Polynomial.C (X 4)) (i : Fin 11) (n : ℕ) :
    read (localRow m f (Polynomial.C (X 4)) (Polynomial.X^2)) i n =
      (f (polynomial m i)).coeff n := by
  have h : f (X 4)=(Polynomial.X^2)^2*Polynomial.C (X 4) := by rw [←pow_mul];exact e
  rw [read,transport m f _ _ h,polynomial]
  split_ifs
  · rfl
  · exact Polynomial.coeff_X_pow_mul _ 2 n

#print axioms natural
#print axioms transport
#print axioms read_value
end
end MF25.ReflectionSixthPacket.Source.Sample
