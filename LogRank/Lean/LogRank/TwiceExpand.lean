module

public import LogRank.TwiceExpandCut

/-! Separate the two boundary terms from the strictly positive cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset Matrix Jet Square Compression
open scoped Classical

section Matrices
variable {I : Type} [Fintype I]

private def bracket (A S T : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, S i j * (A * T * Aᵀ) i j

private theorem bracket_add_left (A S T R : Matrix I I ℝ) :
    bracket A (S+T) R = bracket A S R + bracket A T R := by
  simp only [bracket,Matrix.add_apply,add_mul,sum_add_distrib]

private theorem bracket_add_right (A S T R : Matrix I I ℝ) :
    bracket A R (S+T) = bracket A R S + bracket A R T := by
  simp only [bracket,Matrix.add_mul,Matrix.add_apply,mul_add,sum_add_distrib]

private theorem rank_form (x y : I → ℝ) (S : Matrix I I ℝ) :
    ∑ i, ∑ j, vecMulVec x y i j * S i j = x ⬝ᵥ (S *ᵥ y) := by
  simp only [vecMulVec_apply,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem bracket_left {A : Matrix I I ℝ} (ha : Aᵀ = A)
    (x y : I → ℝ) (S : Matrix I I ℝ) :
    bracket A (vecMulVec x y) S = (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ y)) := by
  rw [bracket,rank_form,← mulVec_mulVec,← mulVec_mulVec,adjoint,ha]

private theorem bracket_right (A S : Matrix I I ℝ) (x y : I → ℝ) :
    bracket A S (vecMulVec x y) = (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ y)) := by
  rw [bracket,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,← rank_form]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private theorem bracket_expand {A B : Matrix I I ℝ} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (u e w : I → ℝ) (he : A *ᵥ e = w) (hw : e ⬝ᵥ w = 0) :
    let S := B + vecMulVec u e + vecMulVec e u
    bracket A S S = 2 * (u ⬝ᵥ w)^2 + 4 * (u ⬝ᵥ (A *ᵥ (B *ᵥ w))) + bracket A B B := by
  have hw' : w ⬝ᵥ e = 0 := (dotProduct_comm _ _).trans hw
  have h₁ : e ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ w := by rw [adjoint,ha,he,dotProduct_comm]
  have h₂ : (A *ᵥ u) ⬝ᵥ e = u ⬝ᵥ w := (dotProduct_comm _ _).trans h₁
  have h₃ : w ⬝ᵥ (B *ᵥ (A *ᵥ u)) = (A *ᵥ u) ⬝ᵥ (B *ᵥ w) := by
    rw [adjoint,hb,dotProduct_comm]
  have h₄ : u ⬝ᵥ (A *ᵥ (B *ᵥ w)) = (A *ᵥ u) ⬝ᵥ (B *ᵥ w) := by rw [adjoint,ha]
  have hop (a b : ℝ) : MulOpposite.op a • b = b*a := rfl
  dsimp only
  simp only [bracket_add_left,bracket_add_right]
  simp only [bracket_left ha,bracket_right,
    he,vecMulVec_mulVec,dotProduct_smul,hop,hw,hw',h₁,h₂,h₃,h₄,
    dotProduct_comm w u]
  ring

end Matrices

variable {Z : Type} [Fintype Z] {k d : ℕ}

private theorem split_boundary {u : Key Z k → ℝ} (hu : u (empty Z k) = 0) :
    Matrix.of (Square.slice u) =
      PairTest.interior u + vecMulVec u (Jet.one Z k) + vecMulVec (Jet.one Z k) u := by
  ext a b
  by_cases ha : a = empty Z k
  · subst a
    simp [PairTest.interior,slice_empty,vecMulVec_apply,hu,empty_one]
  by_cases hb : b = empty Z k
  · subst b
    simp [PairTest.interior,slice_right,vecMulVec_apply,hu,empty_one]
  simp [PairTest.interior,ha,hb,vecMulVec_apply,Jet.one]

private theorem interior_transpose (u : Key Z k → ℝ) :
    (PairTest.interior u)ᵀ = PairTest.interior u := by
  ext a b
  have h : Square.slice u b a = Square.slice u a b :=
    sum_congr rfl fun w _ => congrArg (· * u w) (cut_swap b a w)
  simp only [PairTest.interior,transpose_apply,of_apply,h,or_comm]

omit [Fintype Z] in
private theorem joined_transpose (hd : k+k ≤ d) {v : Key Z d → ℝ} (hv : central v) :
    (joined hd v)ᵀ = joined hd v := by
  ext a b
  exact hv _ _ List.perm_append_comm

private theorem joined_one (hd : k+k ≤ d) (h : k ≤ d) (v : Key Z d → ℝ) :
    joined hd v *ᵥ Jet.one Z k = truncate h v := by
  funext a
  have he : joined hd v a (empty Z k) = truncate h v a :=
    congrArg v (Subtype.ext (List.append_nil a.val))
  simp [mulVec,dotProduct,Jet.one,he]

theorem expand_two (hd : k+k ≤ d) (h : k ≤ d) {p v : Key Z d → ℝ}
    (hp : DegreeLE p k) (h0 : p (empty Z d) = 0)
    (hv : central v) (hz : v (empty Z d) = 0) :
    let u := truncate h p
    let A := joined hd v
    let B := PairTest.interior u
    let w := truncate h v
    (concat p p) ⬝ᵥ mix v v = 2*(p ⬝ᵥ v)^2 + 4*(u ⬝ᵥ (A *ᵥ (B *ᵥ w))) +
      (∑ i, ∑ j, B i j * (A * B * Aᵀ) i j) := by
  have hu : truncate h p (empty Z k) = 0 := h0
  have hw : Jet.one Z k ⬝ᵥ truncate h v = 0 := (one_dot _).trans hz
  dsimp only
  rw [full_cut_pair hd h hp v,split_boundary hu,← truncate_dot h hp v]
  exact bracket_expand (joined_transpose hd hv) (interior_transpose (truncate h p))
    _ _ _ (joined_one hd h v) hw

end LogRank.PairTest
