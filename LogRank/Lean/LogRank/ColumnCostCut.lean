module

public import LogRank.StatePickLeak
public import LogRank.JetProjection
public import LogRank.CrossFrame

/-! A projection paid for by the total trace. The residual quadratic bound holds on every vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M : Matrix Z Z ℝ}

omit [Fintype X] [Fintype Y] in
theorem cut (hm : M.PosSemidef) (he : 0 < ε) :
    ∃ P : Matrix Z Z ℝ, Pᵀ = P ∧ P*P = P ∧ ε*P.rank ≤ M.trace ∧
      ∀ v : Z → ℝ, let u := v-P *ᵥ v
                   u ⬝ᵥ M *ᵥ u ≤ ε*(v ⬝ᵥ v) := by
  let V := see hm
  let f : Z → ℝ := fun i => if ε ≤ V.d i then 1 else 0
  let P := rebuild V.O f
  have hp : Pᵀ = P := by
    simp only [P,rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  have hi : P*P = P := by
    unfold P
    rw [build_prod V.right]
    congr 1
    funext i
    simp [f]
  refine ⟨P,hp,hi,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (rebuild_rank V.O f)) he.le)
    rw [← V.sum_d,Fintype.card_subtype,mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ i ∈ univ.filter (fun i => f i ≠ 0), V.d i)
    · apply sum_le_sum
      intro i h
      by_contra! hlt
      exact (mem_filter.mp h).2 (ite_eq_right hlt.not_ge)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => V.nn i
  intro v
  let Q := (1 : Matrix Z Z ℝ)-P
  have hq : Qᵀ = Q := by simp [Q,hp]
  have hc (a : ℝ) : rebuild V.O (fun _ => a) = a • (1 : Matrix Z Z ℝ) := by
    rw [rebuild,show diagonal (fun _ : Z => a) = a • (1 : Matrix Z Z ℝ) by
      ext i j; by_cases h : i = j <;> simp [h],
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,V.left]
  have hQ : Q = rebuild V.O ((fun _ => 1)-f) := by
    rw [← rebuild_sub,hc,one_smul]
  have hr : (ε • (1 : Matrix Z Z ℝ) - Q * M * Q).PosSemidef := by
    conv => arg 1; rhs; lhs; rhs; rw [V.eq]
    rw [← hc ε,hQ,build_prod V.right,build_prod V.right,rebuild_sub]
    apply build_pos
    intro i
    by_cases h : ε ≤ V.d i
    · simp [f,h,he.le]
    simp [f,h,(not_le.mp h).le]
  have hx := (posSemidef_iff_dotProduct_mulVec.mp hr).2 v
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Matrix.mul_assoc,← mulVec_mulVec,dotProduct_mulVec v Q,← mulVec_transpose,hq,
    ← mulVec_mulVec] at hx
  simpa only [Q,sub_mulVec,one_mulVec] using sub_nonneg.mp hx

end LogRank.ColumnCost
