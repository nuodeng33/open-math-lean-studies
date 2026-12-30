module

public import LogRank.ChoiceLeafBase
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Group.Fin.Basic

/-! The sparse inputs indexed by both addresses exhibit a direct sum of
parity matrices. A left inverse of independent columns works in every block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Matrix LogRankConjecture
open scoped Kronecker Classical

private theorem block_floor (I : Type) [Fintype I] [DecidableEq I]
    {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    Fintype.card I * M.rank ≤ ((1 : Matrix I I ℝ) ⊗ₖ M).rank := by
  obtain ⟨c,hc,_⟩ := code_columns M
  let N := M.submatrix id c
  have hl : LinearIndependent ℝ N.col := hc
  choose w hw using fun i : Fin M.rank =>
    hl.vecMul_surjective (fun j => if i = j then 1 else 0)
  let L : Matrix (Fin M.rank) X ℝ := Matrix.of w
  have he : L * N = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact congrFun (hw i) j
  let E : Matrix I I ℝ := 1
  have hr := rank_mul_le_right (E ⊗ₖ L) (E ⊗ₖ N)
  rw [← Matrix.mul_kronecker_mul,he,show E = 1 from rfl,one_mul,
    one_kronecker_one,rank_one,Fintype.card_prod,Fintype.card_fin] at hr
  exact hr.trans (rank_submatrix_le (E ⊗ₖ M) id (fun z : I × Fin M.rank => (z.1,c z.2)))

private theorem parity_floor (d : ℕ) :
    2^d - 1 ≤ (commMatrix (SlotTable.parity d)).rank := by
  let A := Charts.walsh d
  have he : A * (((2:ℝ)^d)⁻¹ • A) = 1 := by
    rw [Matrix.mul_smul,show A*A = _ from Walsh.square d,smul_smul,
      inv_mul_cancel₀ (by positivity),one_smul]
  have hr := rank_mul_le_left A (((2:ℝ)^d)⁻¹ • A)
  rw [he,rank_one,show Fintype.card (Paths.Bits d) = 2^d by simp [Paths.Bits,Paths.Word]] at hr
  have hf := Paths.signed_rank (SlotTable.parity d)
  rw [SlotTable.signed_parity,← matrix_eq] at hf
  exact Nat.sub_le_iff_le_add.mpr (hr.trans hf)

theorem leaf_block_floor (s : ℕ) :
    (2^s)^2 * (2^(2*s)-1) ≤ (commMatrix (leaf s)).rank := by
  let I := Fin (2^s) × Fin (2^s)
  let D := Paths.Bits (2*s)
  let word (x : I × D) : JointAddress.Letters (2^s) (2*s) :=
    fun i => if i = x.1.1 + x.1.2 then x.2 else fun _ => false
  let l (x : I × D) : Leaf s := (x.1.1,word x)
  let r (y : I × D) : Leaf s := (y.1.2,word y)
  let M := commMatrix (SlotTable.parity (2*s))
  have he : (commMatrix (leaf s)).submatrix l r = (1 : Matrix I I ℝ) ⊗ₖ M := by
    ext ⟨⟨p,q⟩,a⟩ ⟨⟨u,v⟩,b⟩
    rw [kroneckerMap_apply,Matrix.one_apply]
    by_cases hp : p = u
    · subst u
      by_cases hq : q = v
      · subst v
        simp [l,r,word,leaf,M,commMatrix]
      have h : ((p,q) : I) ≠ (p,v) := fun e => hq (congrArg Prod.snd e)
      simp [l,r,word,leaf,M,commMatrix,SlotTable.parity,h,Ne.symm hq]
    have h : ((p,q) : I) ≠ (u,v) := fun e => hp (congrArg Prod.fst e)
    simp [l,r,word,leaf,M,commMatrix,SlotTable.parity,h,hp]
  have hr := rank_submatrix_le (commMatrix (leaf s)) l r
  rw [he] at hr
  have hc : Fintype.card I = (2^s)^2 := by simp [I,sq]
  rw [← hc]
  exact (Nat.mul_le_mul_left _ (parity_floor _)).trans ((block_floor I M).trans hr)

end LogRank.ChoiceTree
