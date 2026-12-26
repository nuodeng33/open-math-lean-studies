module

public import TR03.DualNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

variable {k r m : ℕ} {l : ι → ℝ}

/-- A Gram domination uses one fixed denominator and one orientation
for all of the r-set decisions in the smaller problem. -/
theorem fit_small (hl : Positive l) (hk : k ≤ Fintype.card ι)
    (D : Sq ι) (hd : Dᵀ*D = diagonal l) (A : Sq ι)
    (hc : ((4:ℝ) • (1:Sq ι)-Aᵀ*A).PosSemidef) :
    ∃ I : Pick ι k, ∃ F : Matrix I.val ι ℝ,
      en ((1-inc I.val * F)ᵀ * (A*D)) ≤ 4 * x k l := by
  obtain ⟨V,hv⟩ := reverse_gram_swap (A*D)
  have hp : ((4:ℝ) • gram l V - (A*D)*(A*D)ᵀ).PosSemidef := by
    have hh := psd_pull (psd_pull hc D) V.val
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hd,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hh
    rw [hv,transpose_mul,gram]
    simp only [Matrix.mul_assoc] at hh ⊢
    exact hh
  obtain ⟨I,hI⟩ := (x_le_iff hl hk _).mp le_rfl V
  let Z := miss (gram l V) I.val
  refine ⟨I,fit (gram l V) I.val,?_⟩
  change en (Zᵀ * (A*D)) ≤ 4 * x k l
  have he := (psd_pull hp Z).trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,
      smul_eq_mul,sub_nonneg] at he
  have hz : Zᵀ * gram l V * Z = residual (gram l V) I.val := residual_loss (gram_pos hl _) _
  rw [hz] at he
  rw [en_rows,transpose_mul (Zᵀ) (A*D),transpose_transpose]
  have hj := he.trans (mul_le_mul_of_nonneg_left hI (show (0:ℝ) ≤ 4 by norm_num))
  simp only [Matrix.mul_assoc] at hj ⊢
  exact hj

omit [DecidableEq ν] in
/-- A dual sampling bound controls the prediction error on the entire
uncompressed matrix. No rank assumption is made on the sampled rows. -/
theorem fit_large (U : Matrix ν ι ℝ) (hu : Uᵀ*U=1) (J : Finset ι)
    (D : Sq ι) (Q : Sq ι) (hq : inc J * (inc J)ᵀ * D + Q = D)
    (hq' : (inc J)ᵀ * Q = 0) {x : ℝ} (he : en Q ≤ x)
    (S : Matrix ι ν ℝ) (hl : ((12:ℝ) • ((S*(U*inc J))ᵀ*(S*(U*inc J))) - 1).PosDef)
    (hh : ((4:ℝ) • (1:Sq ι)-(S*U)ᵀ*(S*U)).PosSemidef)
    (M : Sq ι) (hm : en ((1-M)ᵀ * ((S*U)*D)) ≤ 4*x) :
    ∃ L : Matrix ι ν ℝ, en (U*D - Lᵀ*Mᵀ*(S*U*D)) ≤ 193*x := by
  let X := U*inc J
  obtain ⟨T,ht,hb⟩ := left (S*X) hl
  let W := (1-M)ᵀ * (S*U*D) - S*U*Q
  have hw : en W ≤ 16*x := by
    refine (en_sub _ _).trans ?_
    have hz := en_bound hh Q
    linarith
  have ht' := en_bound hb W
  have hx : Xᵀ*X=1 := by
    unfold X
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,Matrix.one_mul,inc_isometry]
  have ho : (X*(T*W))ᵀ * (U*Q) = 0 := by
    unfold X
    rw [transpose_mul,transpose_mul U,Matrix.mul_assoc,Matrix.mul_assoc (inc J)ᵀ,
        ← Matrix.mul_assoc Uᵀ,hu,Matrix.one_mul,hq',Matrix.mul_zero]
  let P := (inc J)ᵀ * D
  have hp : X*P + U*Q = U*D := by
    unfold X P
    rw [Matrix.mul_assoc,← Matrix.mul_add,← Matrix.mul_assoc (inc J),hq]
  have hw' : W = S*X*P - Mᵀ*(S*U*D) := by
    have h := congrArg (fun Z => S*Z) hp
    simp only [Matrix.mul_add,← Matrix.mul_assoc] at h
    unfold W
    rw [transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul]
    rw [← h]
    abel
  refine ⟨(X*T)ᵀ,?_⟩
  have hz : U*D - (X*T)ᵀᵀ*Mᵀ*(S*U*D) = X*(T*W)+U*Q := by
    rw [hw',transpose_transpose,Matrix.mul_sub,← Matrix.mul_assoc T,ht,Matrix.one_mul,
      Matrix.mul_sub,← hp]
    simp only [Matrix.mul_assoc]
    abel
  rw [hz,en_add _ _ ho,en_iso hx,en_iso hu]
  linarith

end TR03.Dual
