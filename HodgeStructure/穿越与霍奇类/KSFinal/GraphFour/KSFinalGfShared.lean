import KSFinalGfCounts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

namespace Counts

abbrev Space (n : ℕ) := Fin n → ℚ

def Shared (d a : ℕ) :=
  ∃ (e : Space a →ₗ[ℚ] Space d) (r : Space d →ₗ[ℚ] Space a),
    Function.LeftInverse r e

theorem shared_iff (d a : ℕ) : Shared d a ↔ a ≤ d := by
  constructor
  · rintro ⟨e,r,h⟩
    simpa [Space] using LinearMap.finrank_le_finrank_of_injective (f := e) h.injective
  intro h
  let e : Space a →ₗ[ℚ] Space d := {
    toFun := fun x j => if p : j.val < a then x ⟨j.val,p⟩ else 0
    map_add' := by intro x y; funext j; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by
      intro m x
      funext j
      simp only [Pi.smul_apply,RingHom.id_apply]
      split <;> simp }
  let r : Space d →ₗ[ℚ] Space a := {
    toFun := fun x j => x (Fin.castLE h j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨e,r,fun x => ?_⟩
  funext j
  change (if p : j.val < a then x ⟨j.val,p⟩ else 0) = x j
  simp

variable {V : Type*} [Fintype V]

def Full (d m : V → ℕ) (k : ℕ) :=
  ∀ n : V → ℕ, Shared (copies d n) (k*copies m n)

theorem one_full (d m : V → ℕ) : Full d m 1 ↔ 0 < copies d m := by
  constructor
  · intro h
    have u := (shared_iff _ _).mp (h m)
    rw [show copies m m = 1 by simp [copies,first],one_mul] at u
    exact u
  intro h n
  rw [shared_iff,one_mul]
  exact monotone _ _ h _

theorem degrees (d m : V → ℕ) :
    Full d m 1 ↔ ∀ v, m v ≤ d v ∧ m v % 2 = d v % 2 :=
  (one_full d m).trans (supported d m)

theorem capacity (d m : V → ℕ) (k : ℕ) :
    Full d m k ↔ ∀ n, 0 < copies m n → k ≤ copies d n / copies m n := by
  constructor
  · intro h n p
    exact (Nat.le_div_iff_mul_le p).mpr ((shared_iff _ _).mp (h n))
  intro h n
  rw [shared_iff]
  by_cases p : 0 < copies m n
  · exact (Nat.le_div_iff_mul_le p).mp (h n p)
  rw [Nat.eq_zero_of_not_pos p,mul_zero]
  exact Nat.zero_le _

end Counts

end GraphFour
end KSFinal
