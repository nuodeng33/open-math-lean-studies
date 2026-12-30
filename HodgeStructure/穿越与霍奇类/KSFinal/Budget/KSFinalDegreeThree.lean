import KSFinalJointHalf
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}



open Polynomial

theorem cube_not_rat (x : ℚ) : x^3 ≠ 2 := by
  intro h
  apply (Rat.not_irrational x)
  refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast h) ?_ (by decide)
  rintro ⟨y,hy⟩
  have he : (y:ℝ)^3=2 := by rw [← hy];exact_mod_cast h
  have hs : StrictMono (fun z : ℝ => z^3) :=
    (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  have h1 : (1:ℝ) < (y:ℝ) := hs.lt_iff_lt.mp (by rw [he]; norm_num)
  have h2 : (y:ℝ) < 2 := hs.lt_iff_lt.mp (by rw [he]; norm_num)
  have hi : (1:ℤ)<y := by exact_mod_cast h1
  have hj : y<2 := by exact_mod_cast h2
  omega

theorem simple_cube {x : ℝ} (hx : x^3=2) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 3 := by
  let p : Polynomial ℚ := Polynomial.X^3 - Polynomial.C 2
  have hmon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible p := irreducible_X_pow_sub_C_of_prime (by decide) cube_not_rat
  have hroot : aeval x p = 0 := by simp [p,hx]
  have hmin : p=minpoly ℚ x := minpoly.eq_of_irreducible_of_monic hi hroot hmon
  have hInt : IsIntegral ℚ x := ⟨p,hmon,hroot⟩
  rw [IntermediateField.adjoin.finrank hInt,← hmin]
  rw [show p=Polynomial.X^3 - Polynomial.C 2 from rfl,natDegree_X_pow_sub_C]

theorem cube_exists : ∃ x : ℝ, x^3=2 := by
  have ht := intermediate_value_Icc (by norm_num : (1:ℝ)≤2)
    (f:=fun t : ℝ => t^3) (by fun_prop)
  obtain ⟨x,_,hx⟩ := ht (by norm_num [Set.mem_Icc] : (2:ℝ)∈Set.Icc (1^3) (2^3))
  exact ⟨x,hx⟩

theorem rationals_three (hd : 0<d) :
    (∃ F : FamilyData (fun _ : Fin 3 => (⊥ : IntermediateField ℚ ℝ)) d, F.sharp) ∧
    (∀ F : FamilyData (fun _ : Fin 3 => (⊥ : IntermediateField ℚ ℝ)) d,
      ¬F.complete ∧ ¬F.all) :=
  three_not_four _ hd (by simp [IntermediateField.finrank_bot])

theorem rationals_four (hd : 0<d) :
    ∃ F : FamilyData (fun _ : Fin 4 => (⊥ : IntermediateField ℚ ℝ)) d, F.all :=
  (total_degree hd _).1.mpr (by simp [IntermediateField.finrank_bot])

end Budget
end
end KSFinal
