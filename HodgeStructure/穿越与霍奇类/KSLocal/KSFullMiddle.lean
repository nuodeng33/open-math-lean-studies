import KSFullResolve
import Mathlib.Algebra.Module.LinearMap.Basic

namespace KSKoszul
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]

/-- A homogeneous map of degree one has exactly two components out of
the bottom exterior degree and two into the final degree. -/
structure Odd (R M N : Type*) [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] where
  a : M →ₗ[R] N
  b : M →ₗ[R] N
  c : M →ₗ[R] N
  d : M →ₗ[R] N

def Odd.run (h : Odd R M N) (x : Box M) : Box N :=
   ![0,h.a (x 0),h.b (x 0),h.c (x 1) + h.d (x 2)]

def top (P : M →ₗ[R] N) (x : Box M) : Box N := bottom (P (x 0))

def symbol (f g : R × R) (h : Odd R M N) : M →ₗ[R] N :=
   f.1 • (-h.d) + f.2 • h.c + g.1 • (-h.a) + g.2 • (-h.b)

def boundary (f g : R × R) (h : Odd R M N) (x : Box M) :=
   D g (h.run x) + h.run (D f x)

theorem topClosed (f g : R × R) (P : M →ₗ[R] N) (x : Box M) :
    D g (top P x) - top P (D f x) = 0 := by
  rw [top,restrictClosed,top,gysinClosed,map_zero]
  funext i
  fin_cases i <;> simp [bottom]

theorem symbolEq (f g : R × R) (h : Odd R M N) :
    boundary f g h = top (symbol f g h) := by
  funext x i
  fin_cases i <;> simp [boundary,Odd.run,D,top,symbol,bottom]
  abel

theorem topInjective : Function.Injective (top (R:=R) (M:=M) (N:=N)) := by
  intro A B e
  ext x
  exact congrFun (congrFun e ![x,0,0,0]) 3

theorem middleQuotient (f g : R × R) (P : M →ₗ[R] N) :
    (∃ h, boundary f g h = top P) ↔ combined f g P := by
  constructor
  · rintro ⟨h,e⟩
    rw [symbolEq] at e
    exact ⟨-h.d,h.c,-h.a,-h.b,(topInjective e).symm⟩
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨⟨-c,-d,b,-a⟩,?_⟩
    rw [symbolEq]
    simp [symbol]

theorem compare (f g : R × R) (P Q : M →ₗ[R] N) :
    (∃ h, boundary f g h = top P - top Q) ↔ combined f g (P-Q) := by
  have e : top P - top Q = top (P-Q) := by
    funext x
    rw [Pi.sub_apply,top,top,top,LinearMap.sub_apply,bsub]
  rw [e,middleQuotient]

/-- Restriction into the last slot after Gysin from the initial
one is the degree-two map with coefficient Q ∘ P. -/
theorem composition {A : Type*} [AddCommGroup A] [Module R A]
    (P : M →ₗ[R] A) (Q : A →ₗ[R] N) (x : Box M) :
    bottom (Q (P (x 0))) = top (Q.comp P) x := rfl

end KSKoszul
