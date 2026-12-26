import PresentedPoints
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open BRowBridge OrderedB PresentedPoints
noncomputable section
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def rowPack {R:Type} (v:Fin 11→R) : RowInput R :=
 ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10⟩
def rowUnpack {R:Type} (w:RowInput R) : Fin 11→R :=
 ![w.a,w.b,w.d,w.f,w.g,w.x,w.t,w.u,w.c,w.s,w.r]

lemma pack_unpack {R:Type} (w:RowInput R) : rowPack (rowUnpack w)=w := rfl
lemma unpack_pack {R:Type} (v:Fin 11→R) : rowUnpack (rowPack v)=v := by
 funext i;fin_cases i <;> rfl
lemma rowPack_map {R S:Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ:R→ₐ[ℚ] S) (v:Fin 11→R) : mapInput φ (rowPack v)=rowPack (φ ∘ v) := rfl
lemma rowUnpack_map {R S:Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ:R→ₐ[ℚ] S) (w:RowInput R) : rowUnpack (mapInput φ w)=φ ∘ rowUnpack w := by
 funext i;fin_cases i <;> rfl

/-- The original actual affine source fiber: all polynomial coefficients
of F(z)-q vanish. No localization has been silently made. -/
def affineEquations (q:A[X]) (n:ℕ) : MvPolynomial (Fin 31) A :=
 (AffineB.F MvPolynomial.X).coeff n - algebraMap A _ (q.coeff n)
def rowEquations (q:A[X]) (i:Fin 11) : MvPolynomial (Fin 11) A :=
 rows (q.map (algebraMap A _)) (rowPack MvPolynomial.X) i

abbrev AffineAlgebra (q:A[X]) := Coord (affineEquations q)
abbrev ElevenAlgebra (q:A[X]) := Coord (rowEquations q)

variable {R:Type} [CommRing R] [Nontrivial R] [Algebra A R] [Algebra ℚ R] [IsScalarTower ℚ A R]
def target (q:A[X]) : R[X] := q.map (algebraMap A R)

omit [Nontrivial A] [Nontrivial R] [Algebra ℚ A] [Algebra ℚ R] [IsScalarTower ℚ A R] in
lemma affine_eval (q:A[X]) (v:Fin 31→R) (n:ℕ) :
    MvPolynomial.aeval v (affineEquations q n)=(AffineB.F v).coeff n - (target q : R[X]).coeff n := by
  unfold affineEquations
  have h := congrArg (fun p:R[X]=>p.coeff n)
      (AffineB.map_F (MvPolynomial.aeval v : MvPolynomial (Fin 31) A→ₐ[A] R).toRingHom MvPolynomial.X)
  have hx : (MvPolynomial.aeval v : MvPolynomial (Fin 31) A→ₐ[A] R).toRingHom ∘ MvPolynomial.X=v := by
    funext i;simp [Function.comp_apply]
  rw [hx,coeff_map] at h
  rw [map_sub,show MvPolynomial.aeval v ((AffineB.F MvPolynomial.X).coeff n)=_ from h]
  simp [target,coeff_map]

omit [Nontrivial R] in
lemma row_eval (q:A[X]) (hq:Centered q 32) (v:Fin 11→R) (i:Fin 11) :
    MvPolynomial.aeval v (rowEquations q i)=rows (target q : R[X]) (rowPack v) i := by
  let T := MvPolynomial (Fin 11) A
  let f : T→ₐ[A] R := MvPolynomial.aeval v
  let φ : T→ₐ[ℚ] R := f.restrictScalars ℚ
  have hy : Centered (q.map (algebraMap A T)) 32 :=
    centered_map (IsScalarTower.toAlgHom ℚ A T) (by decide) hq
  have h:=congrFun (rows_map φ hy (rowPack MvPolynomial.X)) i
  have hC : φ.toRingHom.comp (algebraMap A T)=algebraMap A R := by
    ext a
    exact f.commutes a
  have hx : φ ∘ (MvPolynomial.X : Fin 11→T)=v := by
    funext j
    exact MvPolynomial.aeval_X _ _
  rw [rowPack_map,hx,Polynomial.map_map,hC] at h
  exact h

/-- The point condition of the actual coordinate presentation is equivalent
to the original F fiber, on every nontrivial scalar algebra. -/
def affinePointEquiv (q:A[X]) :
    Point (affineEquations q) R ≃ {z:AffineB.Labels R // AffineB.F z=target q} where
  toFun v:=⟨v.val,by
    ext n
    have h:=v.property n
    rw [affine_eval] at h
    exact sub_eq_zero.mp h⟩
  invFun z:=⟨z.val,by intro n;rw [affine_eval,z.property,sub_self]⟩
  left_inv _:=rfl
  right_inv _:=rfl

def elevenPointEquiv (q:A[X]) (hq:Centered q 32) :
    Point (rowEquations q) R ≃ {w:RowInput R // rows (target q) w=0} where
  toFun v:=⟨rowPack v.val,by
    funext i
    have h:=v.property i
    rw [row_eval q hq] at h
    exact h⟩
  invFun w:=⟨rowUnpack w.val,by
    intro i
    rw [row_eval q hq,pack_unpack,w.property]
    rfl⟩
  left_inv v:=Subtype.ext (unpack_pack v.val)
  right_inv w:=Subtype.ext (pack_unpack w.val)

#print axioms affinePointEquiv
#print axioms elevenPointEquiv
end
end MultiplicationBudget.BCoordAlgebra
