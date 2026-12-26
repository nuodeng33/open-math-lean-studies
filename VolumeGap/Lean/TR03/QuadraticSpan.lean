module

public import TR03.Budget
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coordinatewise products of two vectors in a common real d-dimensional
range belong to a single projected space of dimension at most d(d+1)/2.
The construction includes the zero projection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {d : ℕ}

omit [DecidableEq ι] in
private theorem projection_expansion (hp : Projection P) (ht : P.trace = d) :
    ∃ v : Fin d → ι → ℝ, P = ∑ j, vecMulVec (v j) (v j) := by
  induction d generalizing P with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [hp.zero (by simpa using ht),sum_of_isEmpty]
  | succ d ih =>
    have ht' : P.trace = (d : ℝ) + 1 := by simpa using ht
    obtain ⟨a,ha,ha'⟩ := hp.unit (by linarith)
    obtain ⟨hR,htR,_⟩ := hp.peel a ha ha'
    obtain ⟨v,hv⟩ := ih hR (by linarith)
    refine ⟨Fin.cons a v, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)

private theorem column_proj {κ : Type} [Fintype κ] (U : Matrix ι κ ℝ) :
    ∃ Q : Sq ι, Projection Q ∧ Q.trace ≤ (Fintype.card κ : ℝ) ∧ Q * U = U := by
  obtain ⟨Q,hq,he,ht⟩ := support_projector (isHermitian_mul_conjTranspose_self U)
  refine ⟨Q,hq,?_,?_⟩
  · rw [ht]
    exact_mod_cast (rank_mul_le_left U Uᴴ).trans U.rank_le_card_width
  · have hz : (Q-1) * U = 0 :=
      (mul_self_mul_conjTranspose_eq_zero U (Q-1)).mp (by
        rw [Matrix.sub_mul,he,Matrix.one_mul,sub_self])
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz

private theorem pair_count (d : ℕ) :
    (Fintype.card (Sym2 (Fin d)) : ℝ) ≤ (d : ℝ) * ((d : ℝ)+1) / 2 := by
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm (d : ℝ)]
  exact_mod_cast Nat.div_mul_le_self ((d+1)*d) 2

theorem product_support (hp : Projection P) (ht : P.trace = d) :
    ∃ Q : Sq ι, Projection Q ∧ Q.trace ≤ (d : ℝ)*((d:ℝ)+1)/2 ∧
      ∀ x y : ι → ℝ, P *ᵥ x = x → P *ᵥ y = y →
        Q *ᵥ (fun i => x i * y i) = (fun i => x i * y i) := by
  obtain ⟨v,hv⟩ := projection_expansion hp ht
  let U : Matrix ι (Sym2 (Fin d)) ℝ := Matrix.of fun i =>
    Sym2.lift ⟨fun j k => v j i * v k i, fun j k => mul_comm _ _⟩
  obtain ⟨Q,hq,htq,he⟩ := column_proj U
  have hc (j k : Fin d) :
      Q *ᵥ (fun i => v j i * v k i) = (fun i => v j i * v k i) := by
    ext i
    exact congrArg (fun M => M i (Sym2.mk j k)) he
  refine ⟨Q,hq,htq.trans (pair_count d),?_⟩
  intro x y hx hy
  have hr : (fun i => x i * y i) =
      ∑ j, ∑ k, ((v j ⬝ᵥ x)*(v k ⬝ᵥ y)) • (fun i => v j i * v k i) := by
    have hx' := hx.symm
    have hy' := hy.symm
    rw [hv,sum_mulVec] at hx' hy'
    ext i
    rw [congrFun hx' i,congrFun hy' i]
    simp only [Finset.sum_apply,vecMulVec_mulVec,Pi.smul_apply,smul_eq_mul,
      op_smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [hr]
  simp only [mulVec_sum,mulVec_smul,hc]

theorem quadratic_support (hp : Projection P) (ht : P.trace = d) :
    ∃ Q : Sq ι, Projection Q ∧ Q.trace ≤ (d : ℝ)*((d:ℝ)+1)/2 ∧
      ∀ x : ι → ℝ, P *ᵥ x = x →
        Q *ᵥ (fun i => x i ^ 2) = (fun i => x i ^ 2) := by
  obtain ⟨Q,hq,hb,h⟩ := product_support hp ht
  exact ⟨Q,hq,hb,fun x hx => by simpa only [pow_two] using h x x hx hx⟩

end TR03