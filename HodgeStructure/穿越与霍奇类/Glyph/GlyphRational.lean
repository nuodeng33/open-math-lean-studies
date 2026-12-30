import GlyphAll
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

theorem integerVersion (u : I → ℚ) :
    ∃ v : I → ℤ, ∃ D : ℚ, D ≠ 0 ∧ ∀ i, (v i : ℚ) = D * u i := by
  have h (i : I) : ((u i).den : ℤ) ≠ 0 := by exact_mod_cast (u i).den_ne_zero
  obtain ⟨D,w,hd,hw,_⟩ := commonProduct _ h
  refine ⟨fun i => (u i).num * w i,(D:ℚ),by exact_mod_cast hd,?_⟩
  intro i
  simp only [Int.cast_mul,←hw i,Int.cast_natCast]
  rw [mul_right_comm, mul_comm ((u i).den : ℚ),Rat.mul_den_eq_num]

def liftRow (a : I → ℚ) := (integerVersion a).choose
def liftTable (M : List (I → ℚ)) := M.map liftRow
def qdot (a t : I → ℚ) := ∑ i, a i * t i
def qDep (M : List (I → ℚ)) (s : Set I) : Prop :=
  ∃ t : I → ℚ, t ≠ 0 ∧ (∀ i ∉ s, t i = 0) ∧ ∀ a ∈ M, qdot a t = 0

theorem liftEntry (a : I → ℚ) (i : I) : liftRow a i = 0 ↔ a i = 0 := by
  obtain ⟨D,hd,h⟩ := (integerVersion a).choose_spec
  change (integerVersion a).choose i = 0 ↔ _
  rw [← Int.cast_eq_zero (α := ℚ),h i,mul_eq_zero,or_iff_right hd]

theorem liftEval (a : I → ℚ) (v : I → ℤ) :
    dot (liftRow a) v = 0 ↔ qdot a (fun i => (v i : ℚ)) = 0 := by
  obtain ⟨D,hd,h⟩ := (integerVersion a).choose_spec
  have he : ((dot (liftRow a) v):ℚ) = D * qdot a (fun i => (v i:ℚ)) := by
    simp only [dot,qdot,Int.cast_sum,Int.cast_mul,liftRow,h,mul_assoc,mul_sum]
  rw [← Int.cast_eq_zero (α := ℚ),he,mul_eq_zero,or_iff_right hd]

end
end FiniteHodge
