import KSFullLiveSupport
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace KSAmbient
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

structure Step (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] where
  d : Module.End R M
  e : Module.End R N
  a : M →ₗ[R] N

variable {R S M N P Q : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]

namespace Step

def closed (A : Step R M N) := ∀ x, A.e (A.a x) + A.a (A.d x) = 0

def live (A : Step R M N) := ¬nullOne R A.d A.e A.a

def cert (A : Step R M N) := A.closed ∧ A.live

def chain (A : Step R M N) := (∀ x, A.d (A.d x) = 0) ∧ (∀ y, A.e (A.e y) = 0)

def flip (A : Step R M N) : Step R M N := ⟨-A.d,-A.e,-A.a⟩

theorem twice (A : Step R M N) : A.flip.flip = A := by simp [flip]

theorem flipLive (A : Step R M N) (h : A.live) : A.flip.live := by
  rintro ⟨H,c⟩
  refine h ⟨H, fun x => ?_⟩
  have q := c x
  simp only [flip,LinearMap.neg_apply,map_neg] at q
  exact neg_injective (by rw [q];abel)

/-- One more spectator factor K(f)[-1], on the left. -/
def differentialAt (f : S × S) (d : Module.End S P) : Module.End S (Box P) where
  toFun x := ![-d (x 0), -(f.2 • x 0) + d (x 1),
    f.1 • x 0 + d (x 2), f.1 • x 1 + f.2 • x 2 - d (x 3)]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [smul_add] <;> abel
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp [smul_add,smul_sub,smul_comm c]

def arrowAt (a : P →ₗ[S] Q) : Box P →ₗ[S] Box Q where
  toFun x := ![-a (x 0),a (x 1),a (x 2),-a (x 3)]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp

def append (f : S × S) (B : Step S P Q) : Step S (Box P) (Box Q) :=
  ⟨differentialAt f B.d,differentialAt f B.e,arrowAt B.a⟩

theorem appendSquare {d : Module.End S P} (h : ∀ x, d (d x) = 0)
    (f : S × S) (x : Box P) :
    differentialAt f d (differentialAt f d x) = 0 := by
  funext i
  fin_cases i <;> simp [differentialAt,smul_add,h]
  rw [smul_comm f.2 f.1]
  abel

theorem appendChain (B : Step S P Q) (h : B.chain) (f : S × S) :
    (append f B).chain := ⟨appendSquare h.1 f,appendSquare h.2 f⟩

end Step

end
end KSAmbient