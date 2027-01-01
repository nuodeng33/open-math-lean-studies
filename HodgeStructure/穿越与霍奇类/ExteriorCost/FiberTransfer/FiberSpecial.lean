import FiberTube
namespace FiberTransfer
variable {G I Z V A : Type*} [Fintype G] [AddCommGroup I] [AddCommGroup Z]
   [AddCommGroup V] [AddCommGroup A]

structure Tube (c : G → ℤ) (r : G → I → I)
    (s : G → Z → Z) (t : G → V → V) (A : Type*) [AddCommGroup A] where
  old : I →+ Z
  nearby : I →+ V
  eOld : ∀ g x, old (r g x) = s g (old x)
  eNear : ∀ g x, nearby (r g x) = t g (nearby x)
  pair : Z → Z → A
  fresh : V → V → A
  count : ∀ x y, pair (old x) (old y) = fresh (nearby x) (nearby y)
  zero : ∀ v, fresh 0 v = 0
  gone : ∀ v, combine c t v = 0

variable {c : G → ℤ} {r : G → I → I} {s : G → Z → Z} {t : G → V → V}
    (u : Tube c r s t A)

theorem isotropic (x y : I) : u.pair (combine c s (u.old x)) (u.old y) = 0 := by
  rw [←commute c r s u.old u.eOld, u.count, transfer_zero c r t u.nearby u.eNear u.gone, u.zero]

theorem supported
    (polar : ∀ x : I,
      (∀ y : I, u.pair (combine c s (u.old x)) (combine c s (u.old y)) = 0) →
      combine c s (u.old x) = 0) (x : I) :
    combine c s (u.old x) = 0 := by
  apply polar
  intro y
  rw [←commute c r s u.old u.eOld y]
  exact isotropic u x _

theorem separated (M : Type*) [AddCommGroup M]
    (f : Z →+ M) (kill : ∀ x : I, (∀ y : I, u.pair (u.old x) (u.old y) = 0) →
       f (u.old x) = 0) (x : I) :
     f (combine c s (u.old x)) = 0 := by
  rw [←commute c r s u.old u.eOld x]
  apply kill
  intro y
  rw [commute c r s u.old u.eOld]
  exact isotropic u x y

end FiberTransfer
