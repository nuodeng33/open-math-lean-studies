import FirstRank.Rows0
import FirstRank.Rows1
import FirstRank.Rows2
import FirstRank.Rows3
import FirstRank.Rows4
import FirstRank.Rows5
import FirstRank.Rows6
import FirstRank.Lift

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

theorem all_checks (i : Fin 465) : ∃ a q, Good strings i.val a q := by
  by_cases hj15 : i.val < 15
  · exact test000_pass i.val (by omega) hj15
  by_cases hj30 : i.val < 30
  · exact test015_pass i.val (by omega) hj30
  by_cases hj45 : i.val < 45
  · exact test030_pass i.val (by omega) hj45
  by_cases hj60 : i.val < 60
  · exact test045_pass i.val (by omega) hj60
  by_cases hj75 : i.val < 75
  · exact test060_pass i.val (by omega) hj75
  by_cases hj90 : i.val < 90
  · exact test075_pass i.val (by omega) hj90
  by_cases hj105 : i.val < 105
  · exact test090_pass i.val (by omega) hj105
  by_cases hj120 : i.val < 120
  · exact test105_pass i.val (by omega) hj120
  by_cases hj135 : i.val < 135
  · exact test120_pass i.val (by omega) hj135
  by_cases hj150 : i.val < 150
  · exact test135_pass i.val (by omega) hj150
  by_cases hj165 : i.val < 165
  · exact test150_pass i.val (by omega) hj165
  by_cases hj180 : i.val < 180
  · exact test165_pass i.val (by omega) hj180
  by_cases hj195 : i.val < 195
  · exact test180_pass i.val (by omega) hj195
  by_cases hj210 : i.val < 210
  · exact test195_pass i.val (by omega) hj210
  by_cases hj225 : i.val < 225
  · exact test210_pass i.val (by omega) hj225
  by_cases hj240 : i.val < 240
  · exact test225_pass i.val (by omega) hj240
  by_cases hj255 : i.val < 255
  · exact test240_pass i.val (by omega) hj255
  by_cases hj270 : i.val < 270
  · exact test255_pass i.val (by omega) hj270
  by_cases hj285 : i.val < 285
  · exact test270_pass i.val (by omega) hj285
  by_cases hj300 : i.val < 300
  · exact test285_pass i.val (by omega) hj300
  by_cases hj315 : i.val < 315
  · exact test300_pass i.val (by omega) hj315
  by_cases hj330 : i.val < 330
  · exact test315_pass i.val (by omega) hj330
  by_cases hj345 : i.val < 345
  · exact test330_pass i.val (by omega) hj345
  by_cases hj360 : i.val < 360
  · exact test345_pass i.val (by omega) hj360
  by_cases hj375 : i.val < 375
  · exact test360_pass i.val (by omega) hj375
  by_cases hj390 : i.val < 390
  · exact test375_pass i.val (by omega) hj390
  by_cases hj405 : i.val < 405
  · exact test390_pass i.val (by omega) hj405
  by_cases hj420 : i.val < 420
  · exact test405_pass i.val (by omega) hj420
  by_cases hj435 : i.val < 435
  · exact test420_pass i.val (by omega) hj435
  by_cases hj450 : i.val < 450
  · exact test435_pass i.val (by omega) hj450
  exact test450_pass i.val (by omega) i.isLt

theorem modular_left_inverse : ∃ L : Matrix (Fin 465) (Fin 619) K₁,
    L*fullMatrix.map (Int.castRingHom K₁) = 1 := by
  refine left_check strings strings_length strings_small _ ?_ all_checks
  intro i j
  rw [strings_eq]
  exact matrix_mod forms form_count form_size i j

theorem full_column_rank : Function.Injective
    (fullMatrix.map (Int.castRingHom K₁)).mulVec := by
  obtain ⟨L,hL⟩ := modular_left_inverse
  intro x y h
  have e := congrArg (Matrix.mulVec L) h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hL,Matrix.one_mulVec,Matrix.one_mulVec] at e

theorem no_slice_zero {F : Type} [Field F] [CharZero F]
    (a k u : F) (h7 : eval a k u P7 = 0) (h11 : eval a k u P11 = 0)
    (h13 : eval a k u P13 = 0) : a=0 ∧ k=0 ∧ u=0 := by
  have h : ∀ i, eval a k u (slices i) = 0 := by
    intro i
    fin_cases i
    · exact h7
    · exact h11
    · exact h13
  have he := matrix_vanish slices shifts table form_count checked_terms a k u h
  obtain ⟨L,hL⟩ := modular_left_inverse
  refine MF25.ReflectionRank.macaulay_obstruction_mod101 fullMatrix L hL a k u
    (vector table a k u) ?_ ?_ ?_ he
  · simp only [vector,show (464 : Fin 465).val = 464 by rfl,endpoints.1,mono,pow_zero,mul_one]
  · simp only [vector,show (29 : Fin 465).val = 29 by rfl,endpoints.2.1,mono,pow_zero,mul_one,one_mul]
  · simp only [vector,Fin.val_zero,endpoints.2.2,mono,pow_zero,mul_one,one_mul]

#print axioms modular_left_inverse
#print axioms full_column_rank
#print axioms no_slice_zero

end
end MultiplicationBudget.BReflection.FirstRank
