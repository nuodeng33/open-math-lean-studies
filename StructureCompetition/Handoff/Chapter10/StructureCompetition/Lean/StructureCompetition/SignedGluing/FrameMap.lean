module

public import StructureCompetition.SignedGluing.Frame

/-!
# A linear frame on the full coefficient vectors

FIVE-JOINT.md §2. The map uses all coefficient slots in Ambient.
Every modeled polynomial has degree at most twenty-four.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def frameMap (P : Prefix) (v : Coords) := coefficients (frame P v)

theorem frame_smul (P : Prefix) (a : ℝ) (v : Coords) :
    frameMap P (a • v) = a • frameMap P v := by
  rw [frameMap,frameMap,← map_smul]
  congr 1
  simp only [frame,Prefix.operand,Prefix.rows,Prefix.low,readQuad,readRows,oldValue,
    Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
  ring

theorem frame_zero (P : Prefix) : frameMap P 0 = 0 := by
  simpa using frame_smul P 0 0

variable {P : Prefix}

theorem rows_square (hh : P.h ≠ 0) (r : Rows) : P.rows r ∈ P.V*P.V := by
  obtain ⟨f,hf,g,hg,he⟩ := rows_single P hh r
  simpa only [sub_add_cancel] using (P.V*P.V).add_mem (V_le_V_square P he)
    (mul_mem_mul (U_le_V P hf) (U_le_V P hg))

theorem frame_square (hh : P.h ≠ 0) (c : Coords) : frame P c ∈ P.V*P.V :=
  (P.V*P.V).add_mem ((P.V*P.V).add_mem
    (mul_mem_mul (T_mem P) (U_le_V P (operand_mem P _))) (rows_square hh _))
    (V_le_V_square P (old_value_mem P _))

theorem frame_map_injective (hh : P.h ≠ 0) : Function.Injective (frameMap P) := by
  have hd (c : Coords) : (frame P c).natDegree ≤ 64 :=
    (square_bound (bounded_V P) _ (frame_square hh c)).trans (by decide)
  intro u v h
  apply frame_injective hh
  rw [← unpack_coefficients (hd u),← unpack_coefficients (hd v)]
  exact congrArg unpack h

theorem square_norm (r : Rows) {K : ℝ} (h : ‖rowsVector r‖ ≤ K) : RowBound K r := by
  have hv (i : Fin 6) : |rowsVector r i| ≤ K :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ i).trans h)
  exact ⟨hv 0,hv 1,hv 2,hv 3,hv 4,hv 5⟩

theorem rows_dist {e : ℝ} {r s : Rows} (h : RowClose e r s) :
    dist (rowsVector r) (rowsVector s) ≤ e := by
  refine (dist_pi_le_iff ((abs_nonneg _).trans h.p)).mpr fun i => ?_
  rw [Real.dist_eq]
  fin_cases i
  · exact h.p
  · exact h.i
  · exact h.j
  · exact h.x
  · exact h.y
  exact h.z

end
end StructureCompetition.SignedGluing
