import KSFinalCiInvariant
import Mathlib.Data.Set.Finite.Basic

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)
variable {ι : Type*} [Fintype ι]

theorem bank_zero {f : ι → V →+ ℤ} (h : ClosedBank G f) (i : ι) :
    ∀ v ∈ R.van, f i v = 0 := by
  have hτ := gram_zero (R.isotropic _ (gram_fixed h))
  apply R.vanishing
  intro g
  obtain ⟨π,hπ⟩ := h g
  rw [hπ]
  exact hτ _

end Pair

def turn (g : G) (f : V →+ ℤ) : V →+ ℤ where
  toFun x := f (g • x)
  map_zero' := by simp
  map_add' := by intro x y; simp [smul_add]

def orbit (G : Type*) [Group G] [DistribMulAction G V] (f : V →+ ℤ) :
    Set (V →+ ℤ) := Set.range (fun g : G ↦ turn g f)

lemma turn_closed (g : G) {f ℓ : V →+ ℤ} (h : ℓ ∈ orbit G f) :
    turn g ℓ ∈ orbit G f := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a*g, by ext x; simp [turn, mul_smul]⟩

def turnPerm (f : V →+ ℤ) (g : G) : Equiv.Perm (orbit G f) where
  toFun ℓ := ⟨turn g ℓ.1, turn_closed g ℓ.2⟩
  invFun ℓ := ⟨turn g⁻¹ ℓ.1, turn_closed g⁻¹ ℓ.2⟩
  left_inv ℓ := by ext x; simp [turn]
  right_inv ℓ := by ext x; simp [turn]

theorem finite_orbit (R : Pair G V) (f : V →+ ℤ) (h : (orbit G f).Finite) :
    ∀ v ∈ R.van, f v = 0 := by
  let := h.fintype
  have hb : ClosedBank G (fun i : orbit G f ↦ i.1) :=
    fun g ↦ ⟨turnPerm f g, fun _ _ ↦ rfl⟩
  have he : f ∈ orbit G f := ⟨1, by ext x; simp [turn]⟩
  exact R.bank_zero hb ⟨f,he⟩

end CompleteLimit
end KSFinal
