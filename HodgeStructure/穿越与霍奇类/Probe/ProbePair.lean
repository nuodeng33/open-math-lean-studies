import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

noncomputable section
namespace ThreeTests
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι]


abbrev Sq (ι : Type*) := Matrix ι ι ℂ
def blind (A X : Sq ι) : Prop := ∀ i j, (A*X) i j = (A*X) j i

def testsBoth [LinearOrder ι] (A B : Sq ι) : Sq ι →ₗ[ℂ] Sq ι where
  toFun X := Matrix.of fun i j =>
    if i < j then (A*X) i j - (A*X) j i else (B*X) i j - (B*X) j i
  map_add' X Y := by
    ext i j
    simp only [of_apply,Matrix.add_apply,mul_add]
    split <;> abel
  map_smul' a X := by
    ext i j
    simp only [of_apply, RingHom.id_apply, Matrix.smul_apply,mul_smul_comm]
    split <;> simp [mul_sub]

theorem pairZero [LinearOrder ι] (A B X : Sq ι) :
    testsBoth A B X = 0 ↔ blind A X ∧ blind B X := by
  constructor
  · intro h
    have he (i j) := Matrix.ext_iff.mpr h i j
    simp only [testsBoth,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.zero_apply] at he
    constructor
    · intro i j
      rcases lt_trichotomy i j with u|u|u
      · exact sub_eq_zero.mp (by simpa [u] using he i j)
      · rw [u]
      · symm; exact sub_eq_zero.mp (by simpa [u] using he j i)
    · intro i j
      by_cases u : i < j
      · symm; exact sub_eq_zero.mp (by simpa [not_lt.mpr u.le] using he j i)
      · exact sub_eq_zero.mp (by simpa [u] using he i j)
  · rintro ⟨hA,hB⟩
    ext i j
    simp only [testsBoth,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.zero_apply]
    split
    · exact sub_eq_zero.mpr (hA i j)
    · exact sub_eq_zero.mpr (hB i j)

theorem pairFails [LinearOrder ι] (A B : Sq ι) (o : ι) :
    ∃ X : Sq ι, X ≠ 0 ∧ blind A X ∧ blind B X := by
  by_contra! h
  have hi : Function.Injective (testsBoth A B) := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro X hx
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨ha,hb⟩ := (pairZero A B X).mp hx
    exact h X hn ha hb
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  have := Matrix.ext_iff.mpr hx o o
  simp [testsBoth] at this

end ThreeTests
