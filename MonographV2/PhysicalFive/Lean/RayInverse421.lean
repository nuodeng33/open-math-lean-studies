import SevenResidueTransfer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Inverse entries specialize by the adjugate formula. The only denominator
is the determinant, whose residue is nonzero by the matrix product test. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B C : Matrix (Fin n) (Fin n) K}

theorem FRed.determinant_and_adjugate (h : ∀ i j, FRed (A i j) (B i j)) :
    FRed A.det B.det ∧ ∀ i j, FRed (A.adjugate i j) (B.adjugate i j) := by
  let D : Matrix (Fin n) (Fin n) graph := fun i j => ⟨(A i j,embed (B i j)),h i j⟩
  let f := (RingHom.fst ℝ E).comp graph.subtype
  let g := (RingHom.snd ℝ E).comp graph.subtype
  have fa : f.mapMatrix D = A := rfl
  have gb : g.mapMatrix D = embed.mapMatrix B := rfl
  constructor
  · have d := D.det.property
    change Red (f D.det) (g D.det) at d
    rw [RingHom.map_det,RingHom.map_det,fa,gb,←RingHom.map_det] at d
    exact d
  intro i j
  have d := (D.adjugate i j).property
  change Red (f.mapMatrix D.adjugate i j) (g.mapMatrix D.adjugate i j) at d
  rw [RingHom.map_adjugate,RingHom.map_adjugate,fa,gb,←RingHom.map_adjugate] at d
  exact d

theorem FRed.inverse_entries (h : ∀ i j, FRed (A i j) (B i j)) (bc : B * C = 1) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ ∀ i j, FRed (A⁻¹ i j) (C i j) := by
  obtain ⟨hd,ha⟩ := FRed.determinant_and_adjugate h
  have hb : B.det ≠ 0 := by
    have e := congrArg Matrix.det bc
    rw [Matrix.det_mul,Matrix.det_one] at e
    exact left_ne_zero_of_mul_eq_one e
  have ia := isUnit_iff_ne_zero.mpr (hd.nonzero hb)
  refine ⟨A.mul_nonsing_inv ia,A.nonsing_inv_mul ia,fun i j => ?_⟩
  have cb : C = B⁻¹ := by
    calc
      C = B⁻¹ * B * C := by rw [B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb),one_mul]
      _ = B⁻¹ := by rw [mul_assoc,bc,mul_one]
  rw [cb,Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  exact (hd.inv hb).mul (ha i j)

theorem FRed.fin_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} {g : ι → K}
    (h : ∀ i, FRed (f i) (g i)) : FRed (∑ i, f i) (∑ i, g i) := by
  let v : ι → graph := fun i => ⟨(f i,embed (g i)),h i⟩
  let a := (RingHom.fst ℝ E).comp graph.subtype
  let b := (RingHom.snd ℝ E).comp graph.subtype
  have d := (∑ i, v i).property
  change Red (a (∑ i,v i)) (b (∑ i,v i)) at d
  rw [map_sum,map_sum] at d
  unfold FRed
  rw [map_sum]
  exact d

theorem FRed.dot {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a b : ι → K}
    (hf : ∀ i, FRed (f i) (a i)) (hg : ∀ i, FRed (g i) (b i)) :
    FRed (dotProduct f g) (dotProduct a b) :=
  FRed.fin_sum fun i => (hf i).mul (hg i)

theorem FRed.product {x : Fin n → ℝ} {u : Fin n → K}
    (h : ∀ i j, FRed (A i j) (B i j)) (hx : ∀ j, FRed (x j) (u j)) (i : Fin n) :
    FRed (A.mulVec x i) (B.mulVec u i) :=
  FRed.dot (h i) hx

#print axioms FRed.inverse_entries
#print axioms FRed.product
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
