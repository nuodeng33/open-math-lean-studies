import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing

/-!
Only degrees 0, 1 and 2 of an associative differential algebra need
to be marked. The two image/kernel inclusions are the degree-two
part of the principle of two types. No extension is an input.
-/
namespace KSTower

structure Operations (R : Type*) [Ring R] where
  zero : AddSubgroup R
  one : AddSubgroup R
  two : AddSubgroup R
  d : R →+ R
  δ : R →+ R
  dd : ∀ x, d (d x) = 0
  δδ : ∀ x, δ (δ x) = 0
  ant : ∀ x, d (δ x) = -δ (d x)
  d₀ : ∀ {x}, x ∈ zero → d x ∈ one
  δ₀ : ∀ {x}, x ∈ zero → δ x ∈ one
  d₁ : ∀ {x}, x ∈ one → d x ∈ two
  δ₁ : ∀ {x}, x ∈ one → δ x ∈ two
  zeroProduct : ∀ {x y}, x ∈ zero → y ∈ zero → x*y ∈ zero
  product : ∀ {x y}, x ∈ one → y ∈ one → x*y ∈ two
  dEven : ∀ {x}, x ∈ zero → ∀ y, d (x*y) = d x*y+x*d y
  dOdd : ∀ {x}, x ∈ one → ∀ y, d (x*y) = d x*y-x*d y
  δEven : ∀ {x}, x ∈ zero → ∀ y, δ (x*y) = δ x*y+x*δ y
  δOdd : ∀ {x}, x ∈ one → ∀ y, δ (x*y) = δ x*y-x*δ y

structure Pair (R : Type*) [Ring R] extends Operations R where
  fromD : ∀ {z}, z ∈ two → δ z = 0 → (∃ x, d x = z) →
    ∃ u, u ∈ zero ∧ d (δ u) = z
  fromDelta : ∀ {z}, z ∈ two → d z = 0 → (∃ x, δ x = z) →
    ∃ u, u ∈ zero ∧ d (δ u) = z

namespace Pair
variable {R : Type*} [Ring R] (D : Pair R)

def curvature (x : R) := D.d x + x*x

def primary (x : R) := x ∈ D.one ∧ D.d x = 0 ∧ ∃ a, D.d a = x*x

def joint (x : R) := x ∈ D.one ∧ D.d x = 0 ∧ D.δ x = 0 ∧ ∃ a, D.δ a = x*x

theorem pick (x : R) (hx : D.primary x) :
    ∃ u, u ∈ D.zero ∧ D.d (D.δ u) = D.δ x :=
  D.fromDelta (D.δ₁ hx.1) (by rw [D.ant,hx.2.1,map_zero,neg_zero]) ⟨x,rfl⟩

theorem changedClass (x t : R) (hx : D.primary x) (ht : t ∈ D.zero) :
    D.primary (x+D.d t) := by
  obtain ⟨h₁,h₂,a,ha⟩ := hx
  refine ⟨D.one.add_mem h₁ (D.d₀ ht),by rw [map_add,h₂,D.dd,add_zero],
    a + t*x - x*t + t*D.d t,?_⟩
  simp only [map_add,map_sub,ha,D.dEven ht,D.dOdd h₁,h₂,D.dd]
  noncomm_ring

theorem normalized (x t : R) (hx : D.primary x) (ht : t ∈ D.zero)
    (he : D.d (D.δ t) = D.δ x) : D.joint (x+D.d t) := by
  have p := D.changedClass _ _ hx ht
  have z : D.δ (x+D.d t) = 0 := by
    rw [map_add,← he,D.ant,neg_add_cancel]
  obtain ⟨w,_,hw⟩ := D.fromD (D.product p.1 p.1)
      (by rw [D.δOdd p.1,z,zero_mul,mul_zero,sub_zero]) p.2.2
  exact ⟨p.1,p.2.1,z,-D.d w,by rw [map_neg,←D.ant,hw]⟩

theorem curvatureType (x : R) (hx : x ∈ D.one) : D.curvature x ∈ D.two :=
  D.two.add_mem (D.d₁ hx) (D.product hx hx)

theorem bianchi (x : R) (hx : x ∈ D.one) :
    D.d (D.curvature x) = D.curvature x * x - x * D.curvature x := by
  rw [curvature,map_add,D.dd,D.dOdd hx]
  noncomm_ring

theorem curvaturePreimage (x t : R) (hx : D.joint x) (ht : t ∈ D.zero) :
    ∃ a, D.δ a = D.curvature (x+D.δ t) := by
  obtain ⟨h₁,h₂,h₃,b,hb⟩ := hx
  refine ⟨b-D.d t-x*t+t*x+t*D.δ t,?_⟩
  simp only [curvature,map_add,map_sub,hb,D.δEven ht,D.δOdd h₁,h₃,D.δδ,h₂,D.ant]
  noncomm_ring

theorem step (x z : R) :
    D.curvature (x-z) = (D.curvature x-D.d z) - x*z - z*x + z*z := by
  rw [curvature,curvature,map_sub]
  noncomm_ring

end Pair
end KSTower
