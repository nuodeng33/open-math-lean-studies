import KSFinalGExact
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


open Polynomial

theorem eleven_not_rat (x : ℚ) : x^11 ≠ 2 := by
  intro h
  apply (Rat.not_irrational x)
  refine irrational_nrt_of_notint_nrt 11 2 (by exact_mod_cast h) ?_ (by decide)
  rintro ⟨y,hy⟩
  have he : (y:ℝ)^11=2 := by rw [← hy];exact_mod_cast h
  have hs : StrictMono (fun z : ℝ => z^11) :=
    (show Odd 11 from ⟨5,rfl⟩).strictMono_pow
  have h1 : (1:ℝ) < (y:ℝ) := hs.lt_iff_lt.mp (by rw [he]; norm_num)
  have h2 : (y:ℝ) < 2 := hs.lt_iff_lt.mp (by rw [he]; norm_num)
  have hi : (1:ℤ)<y := by exact_mod_cast h1
  have hj : y<2 := by exact_mod_cast h2
  omega

theorem simple_eleven {x : ℝ} (hx : x^11=2) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 11 := by
  let p : Polynomial ℚ := Polynomial.X^11 - Polynomial.C 2
  have hmon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible p := irreducible_X_pow_sub_C_of_prime (by decide) eleven_not_rat
  have hroot : aeval x p = 0 := by simp [p,hx]
  have hmin : p=minpoly ℚ x := minpoly.eq_of_irreducible_of_monic hi hroot hmon
  have hInt : IsIntegral ℚ x := ⟨p,hmon,hroot⟩
  rw [IntermediateField.adjoin.finrank hInt,← hmin]
  rw [show p=Polynomial.X^11 - Polynomial.C 2 from rfl,natDegree_X_pow_sub_C]

theorem eleven_exists : ∃ x : ℝ, x^11=2 := by
  have ht := intermediate_value_Icc (by norm_num : (1:ℝ)≤2)
    (f:=fun t : ℝ => t^11) (by fun_prop)
  obtain ⟨x,_,hx⟩ := ht (by norm_num [Set.mem_Icc] : (2:ℝ)∈Set.Icc (1^11) (2^11))
  exact ⟨x,hx⟩


theorem one_eleven (s : Shape 10 9) :
    ∃ t : ℝ, t^11=2 ∧
      let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
      Module.finrank ℚ K=11 ∧
      let D := Domain.separate (fun _ : Unit => K)
      ∃ F : Frames s D, Frames.detect s D F := by
  obtain ⟨t,ht⟩ := eleven_exists
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) :=
    Module.finite_of_finrank_pos (by rw [simple_eleven ht];decide)
  refine ⟨t,ht,simple_eleven ht,?_⟩
  exact (rank_twenty_one s _).mpr (by simp [simple_eleven ht])

theorem eleven_rational (s : Shape 10 9) :
    let D := Domain.separate (fun _ : Fin 11 => (⊥ : IntermediateField ℚ ℝ))
    ∃ F : Frames s D, Frames.detect s D F :=
  (rank_twenty_one s _).mpr (by simp [IntermediateField.finrank_bot])

theorem ten_rational_fail (s : Shape 10 9) :
    let D := Domain.separate (fun _ : Fin 10 => (⊥ : IntermediateField ℚ ℝ))
    ¬ ∃ F : Frames s D, Frames.detect s D F := by
  dsimp only
  rw [rank_twenty_one]
  simp [IntermediateField.finrank_bot]

end Standard
end
end KSFinal
