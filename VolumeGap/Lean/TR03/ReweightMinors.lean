module

public import TR03.Layers
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Determinants under a rank-one change of a projection. The bordered
calculation also covers singular principal blocks and a repeated index. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reweight
open Matrix Finset
variable {ι : Type*} [Fintype ι] {P : Sq ι}

theorem trace_rank (hp : Projection P) : P.trace = (P.rank : ℝ) := by
  have he : LinearMap.IsProj P.mulVecLin.range P.mulVecLin := by
    constructor
    · exact fun x => ⟨x,rfl⟩
    · rintro _ ⟨y,rfl⟩
      change P *ᵥ P *ᵥ y = P *ᵥ y
      rw [mulVec_mulVec,hp.idem]
  rw [← Matrix.trace_mulVecLin_eq,← Matrix.finrank_range_mulVecLin]
  exact he.trace

variable [DecidableEq ι]

theorem det_rank_one {β : Type*} [DecidableEq β] [Fintype β]
    (A : Sq β) (u : β → ℝ) (p a : ℝ)
    (hz : (fromBlocks (Matrix.of fun _ _ : Unit => p)
      (Matrix.of fun (_ : Unit) j => u j)
      (Matrix.of fun i (_ : Unit) => u i) A).det = 0) :
    (A - a • vecMulVec u u).det = (1-a*p)*A.det := by
  let V : Matrix β Unit ℝ := Matrix.of fun i _ => u i
  let W : Matrix Unit β ℝ := Matrix.of fun _ j => u j
  let B : Sq (Unit ⊕ β) := fromBlocks (Matrix.of fun _ _ : Unit => p) W V A
  let b : Unit ⊕ β := .inl ()
  let z : Unit ⊕ β → ℝ := Pi.single b 1
  have h₁ : B.det = 0 := hz
  have h₂ : B.updateRow b z = fromBlocks 1 0 V A := by
    ext (i|i) (j|j) <;> simp [B,b,z,updateRow_apply]
  have h₃ : B.updateRow b ((1-a*p) • z + a • B b) = fromBlocks 1 (a • W) V A := by
    ext (i|i) (j|j) <;> simp [B,b,z,updateRow_apply]
  have h₄ : V * (a • W) = a • vecMulVec u u := by
    ext i j
    simp [V,W,Matrix.mul_apply,vecMulVec_apply]
    ring
  have he := det_updateRow_add B b ((1-a*p) • z) (a • B b)
  rw [h₃,det_fromBlocks_one₁₁,h₄,det_updateRow_smul,det_updateRow_smul,h₂,
    det_fromBlocks_zero₁₂,det_one,one_mul,updateRow_eq_self,h₁,mul_zero,add_zero] at he
  exact he

theorem minor_change (hp : Projection P) (i : ι) (a : ℝ) (S : Finset ι)
    (ht : P.trace = S.card) :
    minor (P - a • vecMulVec (P i) (P i)) S = (1-a*P i i)*minor P S := by
  let f : Unit ⊕ S → ι := Sum.elim (fun _ => i) Subtype.val
  have hz : (P.submatrix f f).det = 0 := by
    by_contra h
    have hr := rank_submatrix_le P f f
    have hu := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    have he : P.rank = S.card := by exact_mod_cast ((trace_rank hp).symm.trans ht)
    rw [hu,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,he] at hr
    omega
  let u (j : S) := P i j.val
  have hb : P.submatrix f f = fromBlocks (Matrix.of fun _ _ : Unit => P i i)
      (Matrix.of fun (_ : Unit) j => u j)
      (Matrix.of fun j (_ : Unit) => u j) (principal P S) := by
    ext (j|j) (k|k)
    · rfl
    · rfl
    · exact hp.pair _ _
    · rfl
  rw [hb] at hz
  exact det_rank_one (principal P S) u (P i i) a hz

end TR03.Reweight
