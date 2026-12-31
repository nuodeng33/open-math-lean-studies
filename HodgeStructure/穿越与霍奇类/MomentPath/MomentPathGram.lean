import MomentPathBase

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

variable {M A : Sq ℝ n}

theorem selfAdjoint (h : M.PosDef) (g : (M * A).PosDef) : Aᵀ * M = M * A := by
  have e := g.isHermitian.eq
  rwa [conjTranspose_mul,h.isHermitian.eq,conjTranspose_eq_transpose_of_trivial] at e

theorem commute_power (h : M.PosDef) (g : (M * A).PosDef) (r : ℕ) :
    (A^r)ᵀ * M = M * A^r := by
  rw [transpose_pow]
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [pow_succ,mul_assoc,selfAdjoint h g,← mul_assoc,ihr,mul_assoc,← pow_succ]

theorem right_unit (g : (M * A).PosDef) : IsUnit A := by
  have hu := g.isUnit
  rw [isUnit_iff_isUnit_det,det_mul] at hu
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu)

theorem pos_step (h : M.PosDef) (g : (M * A).PosDef) {k : ℕ}
    (hk : (M * A^k).PosDef) : (M * A^(k+2)).PosDef := by
  have ht := hk.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (right_unit g))
  rw [conjTranspose_eq_transpose_of_trivial,← mul_assoc,selfAdjoint h g,
    mul_assoc M A (A^k),← pow_succ',mul_assoc,← pow_succ] at ht
  exact ht

theorem pos_power (h : M.PosDef) (g : (M * A).PosDef) (k : ℕ) :
    (M * A^k).PosDef := by
  have H (t : ℕ) : (M * A^t).PosDef ∧ (M * A^(t+1)).PosDef := by
    induction t with
    | zero => simpa using And.intro h g
    | succ t ht => exact ⟨ht.2,pos_step h g ht.1⟩
  exact (H k).1

theorem dual_readings (h : M.PosDef) (g : (M*A).PosDef) (z : Fin n → ℝ) (q k : ℕ) :
    reads A (z ᵥ* M) q k = (orbit A z q)ᵀ * (M * A^k) := by
  ext i j
  change ((z ᵥ* M) ᵥ* A^(k+i.val)) j = ((A^i.val *ᵥ z) ᵥ* (M * A^k)) j
  rw [vecMul_mulVec,← mul_assoc,commute_power h g,mul_assoc,← pow_add,
    add_comm i.val,vecMul_vecMul]

theorem gram (h : M.PosDef) (g : (M*A).PosDef) (z : Fin n → ℝ) (q k : ℕ) :
    hankel (mu A (z ᵥ* M) z) q k =
      (orbit A z q)ᵀ * (M * A^k) * orbit A z q := by
  rw [factor,dual_readings h g]

end MomentPath
