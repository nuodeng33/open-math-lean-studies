module

public import StructureCompetition.MatrixPolynomial.CubeProper
public import StructureCompetition.MatrixPolynomial.GlobalStrict

/-!
# Odd-degree matrix polynomials of either leading sign

The scalar polynomial supplied by the caller is kept unchanged.
Changing its sign to normalize the leading coefficient induces a
single isometry on the output, leaving the input matrix untouched.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

namespace StructureCompetition.MatrixPolynomial

open Polynomial Set Filter

/-- A real odd-degree polynomial. Its leading coefficient may be negative. -/
structure OddRealPoly where
  p : ℝ[X]
  odd_deg : Odd p.natDegree

namespace OddRealPoly

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : OddRealPoly)

lemma lead_ne_zero : P.p.leadingCoeff ≠ 0 := by
  rw [Polynomial.leadingCoeff_ne_zero]
  intro h
  have hp := P.odd_deg
  rw [h,Polynomial.natDegree_zero] at hp
  exact Nat.not_odd_zero hp

/-- Positive-leading representative, without a change of degree. -/
noncomputable def positive : OddPosLeadPoly :=
  if h : 0 < P.p.leadingCoeff then ⟨P.p,P.odd_deg,h⟩
  else ⟨-P.p, by rw [Polynomial.natDegree_neg]; exact P.odd_deg,
    by rw [Polynomial.leadingCoeff_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) P.lead_ne_zero)⟩

lemma positive_p : P.positive.p = if 0 < P.p.leadingCoeff then P.p else -P.p := by
  unfold positive
  split <;> rfl

lemma positive_degree : P.positive.p.natDegree = P.p.natDegree := by
  rw [positive_p]
  split <;> simp

noncomputable def scalarSign : ℝ ≃ᵢ ℝ :=
  if 0 < P.p.leadingCoeff then IsometryEquiv.refl ℝ
  else (LinearIsometryEquiv.neg ℝ (E := ℝ)).toIsometryEquiv

lemma scalarSign_apply (x : ℝ) : P.scalarSign x = if 0 < P.p.leadingCoeff then x else -x := by
  unfold scalarSign
  split <;> rfl

lemma eval_eq (x : ℝ) : P.p.eval x = P.scalarSign (P.positive.p.eval x) := by
  rw [scalarSign_apply, positive_p]
  split <;> simp

lemma eval_injective_iff (x y : ℝ) :
    P.p.eval x = P.p.eval y ↔ P.positive.p.eval x = P.positive.p.eval y := by
  rw [eval_eq,eval_eq, P.scalarSign.injective.eq_iff]

/-- Strict extrema of the original scalar polynomial. -/
def turns (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[≠] x, P.p.eval x < P.p.eval y) ∨
  (∀ᶠ y in 𝓝[≠] x, P.p.eval y < P.p.eval x)

theorem turns_iff (x : ℝ) : P.turns x ↔ StrictTurningPoint P.positive x := by
  unfold turns StrictTurningPoint
  rw [positive_p]
  split
  · rfl
  · simp only [Polynomial.eval_neg, neg_lt_neg_iff]
    exact or_comm

theorem cut_iff (x : ℝ) : x ∈ P.positive.extrFinset ↔ P.turns x :=
  (P.positive.mem_extrFinset_iff_strict x).trans (P.turns_iff x).symm

/-- Reflection on the actual Hermitian output space with its operator metric. -/
noncomputable def reflect : HermitianMat 𝕜 n ≃ᵢ HermitianMat 𝕜 n where
  toFun A := ⟨-A.1, A.2.neg⟩
  invFun A := ⟨-A.1, A.2.neg⟩
  left_inv A := Subtype.ext (neg_neg A.1)
  right_inv A := Subtype.ext (neg_neg A.1)
  isometry_toFun := Isometry.of_dist_eq fun A B => dist_neg_neg A.1 B.1

noncomputable def matrixSign : HermitianMat 𝕜 n ≃ᵢ HermitianMat 𝕜 n :=
  if 0 < P.p.leadingCoeff then IsometryEquiv.refl _ else reflect

lemma matrixSign_zero : P.matrixSign (0 : HermitianMat 𝕜 n) = 0 := by
  unfold matrixSign
  split
  · rfl
  exact Subtype.ext (neg_zero (G := Matrix (Fin n) (Fin n) 𝕜))

/-- Evaluation on the same real symmetric or complex Hermitian matrix. -/
noncomputable def evaluate : HermitianMat 𝕜 n → HermitianMat 𝕜 n :=
  P.matrixSign ∘ matPoly P.positive

theorem evaluate_val (A : HermitianMat 𝕜 n) :
    (P.evaluate A).val = Polynomial.aeval A.val (P.p.map (algebraMap ℝ 𝕜)) := by
  unfold evaluate matrixSign
  split
  next hp =>
    change Polynomial.aeval A.val (P.positive.p.map (algebraMap ℝ 𝕜)) = _
    rw [P.positive_p,ite_eq_left hp]
  next hp =>
    change -Polynomial.aeval A.val (P.positive.p.map (algebraMap ℝ 𝕜)) = _
    rw [P.positive_p,ite_eq_right hp,Polynomial.map_neg,map_neg,neg_neg]

theorem continuous_evaluate : Continuous (P.evaluate (𝕜 := 𝕜) (n := n)) :=
  P.matrixSign.continuous.comp (continuous_matPoly P.positive)

theorem surjective_evaluate : Function.Surjective (P.evaluate (𝕜 := 𝕜) (n := n)) :=
  P.matrixSign.surjective.comp (surjective_matPoly P.positive)

theorem proper_evaluate : IsProperMap (P.evaluate (𝕜 := 𝕜) (n := n)) :=
  P.matrixSign.toHomeomorph.isProperMap.comp (CubicMenus.isProperMap_matPoly P.positive)

end OddRealPoly

end StructureCompetition.MatrixPolynomial
