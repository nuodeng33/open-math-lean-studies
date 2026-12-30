import HaloWidth
import ShoalLocal
import Mathlib.RingTheory.Ideal.Maps
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

structure Aug (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A] where
  res : A →ₐ[k] k
  units : ∀ a, res a ≠ 0 → IsUnit a

def nils (z : Aug k A) : Ideal A := RingHom.ker z.res.toRingHom

theorem central_zero (z : Aug k A) (a : A) : a ∈ nils z ↔ z.res a=0 := Iff.rfl

theorem ground (z : Aug k A) (x : k) : z.res (algebraMap k A x) = x :=
  z.res.commutes x

theorem only_max (z : Aug k A) : (nils z).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  exact fun x => ⟨algebraMap k A x,ground z x⟩

theorem local_eq (z : Aug k A) {m : Ideal A} (h : m.IsMaximal) : m=nils z := by
  apply h.eq_of_le (only_max z).ne_top
  intro a ha
  rw [central_zero]
  exact by_contradiction fun hn => h.ne_top (m.eq_top_of_isUnit_mem ha (z.units _ hn))

def reduce (z : Aug k A) (ι : Type) : (ι → A) →ₗ[k] (ι → k) :=
  LinearMap.pi fun i => z.res.toLinearMap.comp (LinearMap.proj i)

theorem reduce_onto (z : Aug k A) (ι : Type) : Function.Surjective (reduce z ι) :=
  fun x => ⟨fun i => algebraMap k A (x i),funext fun i => ground z (x i)⟩

end Mirror
end
end Sections
