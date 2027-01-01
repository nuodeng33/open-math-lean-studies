import SpecialFiberHeavy

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]
variable (c : Extension R A)
variable {ω : V →ₗ[K] K}

structure Returning (ω : V →ₗ[K] K) (u : Module.End K V) where
  W : Type
  groupW : AddCommGroup W
  modW : @Module K W _ groupW.toAddCommMonoid
  U : Type
  groupU : AddCommGroup U
  modU : @Module K U _ groupU.toAddCommMonoid
  toW : V →ₗ[K] W
  back : W →ₗ[K] V
  sectionMap : W →ₗ[K] U
  project : U →ₗ[K] W
  split : ∀ w, project (sectionMap w) = w
  test : ∀ y, ω (back (project y)) = 0
  result : u = back.comp toW

theorem loses {u : Module.End K V} (s : Returning ω u) (z : V) :
    ω (u z) = 0 := by
  cases s with
  | mk W _ _ U _ _ f g i p hs ht hr =>
     rw [hr]
     exact across g i p hs ht (f z)

end SpecialFiber
