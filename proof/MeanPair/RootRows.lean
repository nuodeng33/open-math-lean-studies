module

public import MeanPair.Crossing

/-! MEAN-PAIR. The second route only requires a real square root of a positive number. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma scalar_root_rows {t : Triple} {s : ℝ} (hs : 0 < s) (he : equation H t s = 0) :
    ∃ x y z : ℝ, squareRows H x y z = t := by
  let x := Real.sqrt s
  have hx : x ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hs' : s = x^2 := (Real.sq_sqrt hs.le).symm
  rw [hs'] at he
  unfold equation at he
  refine ⟨x,(t 0+H.coeff 6*x^2)/(2*x),(t 1+H.coeff 5*x^2)/(2*x),?_⟩
  ext i
  fin_cases i <;> simp [squareRows]
  all_goals field_simp
  all_goals linarith only [he]

lemma recover_square (hh : Centered 8 H) (hy : Y.natDegree ≤ 8)
    (h₇ : Y.coeff 7 = 0) {s : ℝ} (hs : 0 < s)
    (he : equation H (residualRows H Y) s = 0) :
    ∃ Z ∈ E, Y-Z^2 ∈ addRow E H := by
  obtain ⟨x,y,z,eq⟩ := scalar_root_rows hs he
  obtain ⟨hZ,hZ₇,rZ⟩ := row_square_spec H x y z
  refine ⟨_,shiftRows_mem x y z,residual_zero hh ((natDegree_sub_le ..).trans
    (max_le hy hZ)) (by rw [coeff_sub,h₇,hZ₇,sub_self]) ?_⟩
  rw [residual_sub,rZ,eq,sub_self]

lemma quart_square (H : ℝ[X]) (hl : Centered 4 L) :
    (L^2).natDegree ≤ 8 ∧ (L^2).coeff 7 = 0 ∧
      residualRows H (L^2) = squareRows H 1 (L.coeff 2) (L.coeff 1) := by
  obtain ⟨hq,he,hr⟩ := row_square_spec H 1 (L.coeff 2) (L.coeff 1)
  have eq : L^2 = (shiftRows 1 (L.coeff 2) (L.coeff 1))^2 +
      (C (2*L.coeff 0)*L - C (L.coeff 0)^2) := by
    have h := quart_expansion hl
    have hx : shiftRows 1 (L.coeff 2) (L.coeff 1) = L-C (L.coeff 0) := by
      rw [eq_sub_iff_add_eq]
      simpa [shiftRows,quart] using h.symm
    rw [hx,map_mul C,map_ofNat C]
    ring
  let r := C (2*L.coeff 0)*L - C (L.coeff 0)^2
  have low : r.natDegree ≤ 4 := (natDegree_sub_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans hl.cap) (by rw [natDegree_pow,natDegree_C];decide))
  have h₃ : r.coeff 3 = 0 := by
    change (C (2*L.coeff 0)*L - C (L.coeff 0)^2).coeff 3 = 0
    rw [coeff_sub,coeff_C_mul,show L.coeff 3=0 from hl.center,←map_pow]
    rw [coeff_C,ite_eq_right (by decide : ¬ 3 = (0:ℕ)),mul_zero,sub_zero]
  refine ⟨hl.toTop.square.cap,?_,?_⟩
  · rw [eq,coeff_add,he,coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 4 < 7)),zero_add]
  rw [eq,←hr]
  change residualRows H ((shiftRows 1 (L.coeff 2) (L.coeff 1))^2 + r) = _
  unfold residualRows
  simp only [coeff_add,h₃,coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 4 < 5)),
    coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 4 < 6)),
    coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 4 < 8)),add_zero]

end
end MultiplicationBudget.MeanPair
