module
public import DropUnion.SemiDimensionBound
public import DropUnion.SeamAndCEdge
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
def cResidual (p : PrefixParams) (j k l m : ℝ) : Fin 3 → ℝ :=
  (k ^ 2) • A_cEdge p + (2*k) • (j • B0_cEdge p + l • C1_cEdge p + m • C2_cEdge p) + ![0,0,2*l*m]

def cBasis (p : PrefixParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.transpose (Matrix.of ![A_cEdge p, C1_cEdge p, C2_cEdge p])

def cCoord (p : PrefixParams) (v : Fin 3 → ℝ) : Fin 3 → ℝ := (cBasis p)⁻¹ *ᵥ v

lemma cBasis_mulVec (p : PrefixParams) (a b c : ℝ) :
    cBasis p *ᵥ ![a,b,c] = a • A_cEdge p + b • C1_cEdge p + c • C2_cEdge p := by
  ext i
  simp [cBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

lemma cCoord_left_inverse (p : PrefixParams) (hD : p.D0_drop ≠ 0) (v : Fin 3 → ℝ) :
    cCoord p (cBasis p *ᵥ v) = v := by
  unfold cCoord
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
    rw [cBasis,det_cEdge_basis]; exact neg_ne_zero.mpr hD)), Matrix.one_mulVec]

lemma cCoord_add (p : PrefixParams) (v w : Fin 3 → ℝ) :
    cCoord p (v+w) = cCoord p v + cCoord p w := by simp [cCoord, Matrix.mulVec_add]

lemma cCoord_smul (p : PrefixParams) (a : ℝ) (v : Fin 3 → ℝ) :
    cCoord p (a • v) = a • cCoord p v := by simp [cCoord, Matrix.mulVec_smul]

lemma cCoord_A (p : PrefixParams) (hD : p.D0_drop ≠ 0) :
    cCoord p (A_cEdge p) = ![1,0,0] := by
  have h := cCoord_left_inverse p hD ![1,0,0]
  rw [cBasis_mulVec, one_smul, zero_smul, zero_smul, add_zero, add_zero] at h
  exact h

lemma cCoord_C1 (p : PrefixParams) (hD : p.D0_drop ≠ 0) :
    cCoord p (C1_cEdge p) = ![0,1,0] := by
  have h := cCoord_left_inverse p hD ![0,1,0]
  rw [cBasis_mulVec, zero_smul, one_smul, zero_smul, zero_add, add_zero] at h
  exact h

lemma cCoord_C2 (p : PrefixParams) (hD : p.D0_drop ≠ 0) :
    cCoord p (C2_cEdge p) = ![0,0,1] := by
  have h := cCoord_left_inverse p hD ![0,0,1]
  rw [cBasis_mulVec, zero_smul, zero_smul, one_smul, add_zero, zero_add] at h
  exact h

def cGuard1 (p : PrefixParams) (j l : ℝ) : ℝ := j * cCoord p (B0_cEdge p) 1 + l
def cGuard2 (p : PrefixParams) (j m : ℝ) : ℝ := j * cCoord p (B0_cEdge p) 2 + m

/-- Exact exceptional set: for each fixed prefix and j, a single point in the (l,m) plane. -/
theorem cGuard_exception_exact (p : PrefixParams) (j l m : ℝ) :
    cGuard1 p j l = 0 ∧ cGuard2 p j m = 0 ↔
      l = -(j * cCoord p (B0_cEdge p) 1) ∧ m = -(j * cCoord p (B0_cEdge p) 2) := by
  unfold cGuard1 cGuard2
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩

lemma cCoord_residual (p : PrefixParams) (hD : p.D0_drop ≠ 0) (j k l m : ℝ) :
    cCoord p (cResidual p j k l m - ![0,0,2*l*m]) 1 = 2*k*cGuard1 p j l ∧
    cCoord p (cResidual p j k l m - ![0,0,2*l*m]) 2 = 2*k*cGuard2 p j m := by
  unfold cResidual cGuard1 cGuard2
  rw [add_sub_cancel_right, cCoord_add, cCoord_smul, cCoord_smul, cCoord_add, cCoord_add,
    cCoord_smul, cCoord_smul, cCoord_smul, cCoord_A p hD, cCoord_C1 p hD, cCoord_C2 p hD]
  constructor <;> simp [Pi.smul_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail]

/-- Explicit rational left inverse, valid against every competitor in the same fixed j,l,m slice. -/
def cRecoverK (p : PrefixParams) (j l m : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  let w := cCoord p (v - ![0,0,2*l*m])
  (w 1 * cGuard1 p j l + w 2 * cGuard2 p j m) /
    (2 * (cGuard1 p j l ^ 2 + cGuard2 p j m ^ 2))

theorem cRecoverK_correct (p : PrefixParams) (hD : p.D0_drop ≠ 0) (j k l m : ℝ)
    (hg : cGuard1 p j l ≠ 0 ∨ cGuard2 p j m ≠ 0) :
    cRecoverK p j l m (cResidual p j k l m) = k := by
  unfold cRecoverK
  dsimp
  rw [(cCoord_residual p hD j k l m).1, (cCoord_residual p hD j k l m).2]
  have hh : 0 < cGuard1 p j l ^ 2 + cGuard2 p j m ^ 2 := by
    rcases hg with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  field_simp

theorem cResidual_injective (p : PrefixParams) (hD : p.D0_drop ≠ 0) (j l m : ℝ)
    (hg : cGuard1 p j l ≠ 0 ∨ cGuard2 p j m ≠ 0) :
    Function.Injective (fun k => cResidual p j k l m) := by
  intro k k' he
  simpa [cRecoverK_correct p hD _ _ _ _ hg] using congrArg (cRecoverK p j l m) he

#print axioms cGuard_exception_exact
#print axioms cRecoverK_correct
#print axioms cResidual_injective
end
end MultiplicationBudget.DropUnion
