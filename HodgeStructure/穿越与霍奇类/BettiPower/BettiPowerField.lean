import BettiPowerRate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic

noncomputable section
namespace BettiPower
open Real

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

theorem lattice_grid (x b : I → L) (hb : ∀ i, b i ≠ 0) (p : MvPolynomial I L)
    (hz : ∀ z : I → ℤ, MvPolynomial.eval (fun i => x i + b i * z i) p = 0) : p = 0 := by
  let line := fun i => fun k : ℤ => x i + b i * k
  have hi : ∀ i, (Set.range (line i)).Infinite := by
    intro i
    apply Set.infinite_range_of_injective
    intro k l h
    exact Int.cast_injective (mul_left_cancel₀ (hb i) (add_left_cancel h))
  apply MvPolynomial.funext_set _ hi
  intro y hy
  have hh : ∀ i, ∃ n, line i n = y i := fun i => hy i (Set.mem_univ i)
  choose z he using hh
  rw [map_zero,← funext he]
  exact hz z

omit [CharZero L] in
theorem keep_relation (x : I → L) (p : MvPolynomial I K)
    (h : MvPolynomial.aeval x p = 0) (g : L →ₐ[K] L) :
    MvPolynomial.eval (fun i => g (x i)) (MvPolynomial.map (algebraMap K L) p) = 0 := by
  rw [MvPolynomial.eval_map,← MvPolynomial.aeval_def,← MvPolynomial.comp_aeval,
    AlgHom.comp_apply,h,map_zero]

/-- Apply to a function field of period coordinates. The maps are over
the given base field. There is no dependence on special point values. -/
theorem independent (x b : I → L) (hb : ∀ i, b i ≠ 0)
    (realize : ∀ z : I → ℤ, ∃ g : L →ₐ[K] L, ∀ i, g (x i) = x i + b i * z i) :
    AlgebraicIndependent K x := by
  rw [algebraicIndependent_iff]
  intro p hp
  apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [map_zero]
  apply lattice_grid x b hb
  intro z
  obtain ⟨g,hg⟩ := realize z
  have hu := keep_relation x p hp g
  simp_rw [hg] at hu
  exact hu

end BettiPower
