import KSFullCovBasis

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {I R M : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    [AddCommGroup M] [Module R M]

omit [Fintype I] in
theorem tensorSingle (i j k l : I) (x : R) :
    Change.flatten.symm (Matrix.single (i,j) (k,l) x) =
      outer (Matrix.single i k x) (Matrix.single j l 1) := by
  funext a b c d
  change Matrix.single (i,j) (k,l) x (a,b) (c,d) = _
  simp [outer,Matrix.single,mul_ite,ite_and]
  split_ifs <;> simp_all

theorem linearExt (F G : FourBox I R →ₗ[R] M)
    (p : ∀ X Y, F (outer X Y) = G (outer X Y)) : F=G := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := Change.flatten.symm.surjective x
  induction y using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b e d => rw [map_add,map_add,map_add,e,d]
  | h_std_basis e f x =>
    rcases e with ⟨i,j⟩
    rcases f with ⟨k,l⟩
    rw [tensorSingle]
    exact p _ _

variable {T : Type*} [AddCommGroup T]

def replace (L : Reflection T I R) (G : T → Change I R) : Reflection T I R where
  θ x := Change.hom (G x) (G (-x)) (L.θ x)
  coherence := by
    intro x
    rw [neg_neg,Change.fusion,L.coherence,Change.unit]

theorem reverse (L : Reflection T I R) (G : T → Change I R) (v : T) :
    Change.hom (G v) (G (-v)) (L.θ v) = (replace L G).θ v := rfl

section
variable (G : T → Change I R) (v : KSLocal.Chart T)

def entry (i : Bool) :=
  if i then Change.hom (G v.w) (G v.b) else Change.hom (G v.x) (G v.a)

def exit (i : Bool) :=
  if i then Change.hom (G v.w) (G v.a) else Change.hom (G v.x) (G v.b)

def full (i : Bool) :=
  if i then Change.four (G v.c) (G v.d) (G v.y) (G v.z)
  else Change.four (G v.x) (G v.w) (G v.a) (G v.b)

def first : Bool → Fin 4 := fun b => if b then 3 else 0
def lastAt : Bool → Fin 4 := fun b => if b then 2 else 1

theorem atMeeting (i j : Bool) (h : v.meets (Reflection.which i j)) :
    v.h (first i) = 0 ∧ v.h (lastAt j) = 0 := by
  cases i <;> cases j <;> exact h

end

end
end KSCov