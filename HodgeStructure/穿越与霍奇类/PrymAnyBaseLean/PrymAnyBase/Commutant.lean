/-! Matrix-unit equations from a full family of translations. -/
namespace PrymAnyBase

variable {R I J : Type} [Lean.Grind.CommRing R] [DecidableEq I] [DecidableEq J]

def delta (R : Type) [Lean.Grind.CommRing R] (x y : I) : R := if x=y then 1 else 0

theorem diagonal (A : I → I → R) (D : J → J → R)
    (i : I) (j : J)
    (h : ∀ a b x y, A a x * delta R y b = delta R a x * D y b) :
    A i i=D j j := by
  have t := h i j i j
  simp only [delta,ite_true] at t
  grind

theorem blocks (A : I → I → R) (D : J → J → R)
    (i : I) (j : J)
    (h : ∀ a b x y, A a x * delta R y b = delta R a x * D y b) :
    (∀ a x, A a x = delta R a x * A i i) ∧
    (∀ y b, D y b = delta R y b * A i i) := by
  have ht := diagonal A D i j h
  constructor
  · intro a x
    have hx := h a j x j
    simp [delta] at hx ⊢
    grind
  · intro y b
    have hx := h i b i y
    simp [delta] at hx ⊢
    grind

theorem scalar (A : I → I → R) (U : I → J → R)
    (C : J → I → R) (D : J → J → R)
    (i : I) (j : J)
    (h : ∀ a b x y, A a x * delta R y b = delta R a x * D y b)
    (k : ∀ a x y, delta R a x * C y x = 0)
    (T : (I → R) → (I → R)) (fixed : ∀ f, T f=f → ∀ x, f x=0)
    (hu : ∀ y, T (fun x => U x y)=fun x => U x y) :
    (∀ a x, A a x = delta R a x * A i i) ∧
    (∀ y b, D y b = delta R y b * A i i) ∧
    (∀ x y, U x y=0) ∧ (∀ y x, C y x=0) := by
  have bh := blocks A D i j h
  refine ⟨bh.1,bh.2,fun x y => fixed _ (hu y) x,?_⟩
  intro y x
  have e := k x x y
  simp [delta] at e
  grind

end PrymAnyBase
