module

public import LogRank.TwinMinor
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Sum

/-! Maximal twin minors and extension by one pivot on each side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ}

namespace TwinMinor

def empty (A : Matrix Y (Fin r) ℝ) : TwinMinor A 0 where
  pick := Fin.elim0
  left := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  right := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  disjoint i := Fin.elim0 i
  left_inj := fun _ _ _ => Subsingleton.elim _ _
  right_inj := fun _ _ _ => Subsingleton.elim _ _

theorem size (W : TwinMinor A k) : k+k ≤ r := by
  have h := W.left.injective.sumElim W.right.injective W.disjoint
  simpa using Fintype.card_le_of_injective _ h

/-- Maximal order is well-defined even for a matrix with no rows. -/
def maxOrder (A : Matrix Y (Fin r) ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => Nonempty (TwinMinor A k)) r

theorem maxOrder_attained (A : Matrix Y (Fin r) ℝ) : Nonempty (TwinMinor A (maxOrder A)) := by
  classical
  exact Nat.findGreatest_spec (P := fun k => Nonempty (TwinMinor A k))
    (Nat.zero_le r) ⟨empty A⟩

theorem le_maxOrder (W : TwinMinor A k) : k ≤ maxOrder A := by
  classical
  exact Nat.le_findGreatest (P := fun k => Nonempty (TwinMinor A k))
    ((Nat.le_add_right _ _).trans W.size) ⟨W⟩

theorem maxOrder_no_succ (A : Matrix Y (Fin r) ℝ) :
    ¬ Nonempty (TwinMinor A (maxOrder A+1)) := by
  rintro ⟨W⟩
  exact Nat.not_succ_le_self _ W.le_maxOrder

theorem exists_maximal (A : Matrix Y (Fin r) ℝ) :
    ∃ k : ℕ, Nonempty (TwinMinor A k) ∧ (∀ j, Nonempty (TwinMinor A j) → j ≤ k) ∧
      ¬ Nonempty (TwinMinor A (k+1)) :=
  ⟨maxOrder A,maxOrder_attained A,fun _ h => h.elim le_maxOrder,maxOrder_no_succ A⟩

def Outside (W : TwinMinor A k) (p : Fin r) : Prop :=
  p ∉ Set.range W.left ∧ p ∉ Set.range W.right

def residual (W : TwinMinor A k) (y : Y) (a : Fin k → ℝ) (i : Fin r) : ℝ :=
  A y i - ∑ j, a j * A (W.pick j) i

theorem matching (W : TwinMinor A k) (u : Fin k ↪ Fin r)
    (hu : Function.Injective (A.submatrix W.pick u).mulVec) (y : Y) :
    ∃ a : Fin k → ℝ, ∀ i, W.residual y a (u i) = 0 := by
  obtain ⟨a,ha⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hu) (fun i => A y (u i))
  exact ⟨a,fun i => sub_eq_zero.mpr (congrFun ha i).symm⟩

/-- Elementary elimination at the new row. The old pivot columns
cancel, and the remaining equation tests the new coordinate. -/
theorem pivot (W : TwinMinor A k) (u : Fin k ↪ Fin r)
    (hu : Function.Injective (A.submatrix W.pick u).mulVec)
    {y : Y} {a : Fin k → ℝ} (ha : ∀ i, W.residual y a (u i) = 0)
    {p : Fin r} (hp : W.residual y a p ≠ 0) :
    Function.Injective (A.submatrix (Fin.cons y W.pick : Fin (k+1) → Y)
      (Fin.cons p u : Fin (k+1) → Fin r)).mulVec := by
  let P := A.submatrix (Fin.cons y W.pick : Fin (k+1) → Y)
      (Fin.cons p u : Fin (k+1) → Fin r)
  let B := A.submatrix W.pick u
  apply (injective_iff_map_eq_zero P.mulVecLin).mpr
  intro v hv
  let z (j : Fin k) := v j.succ
  have h0 : A y p * v 0 + ∑ j, A y (u j) * z j = 0 := by
    have h : ∑ j, P 0 j * v j = 0 := congrFun hv 0
    rw [Fin.sum_univ_succ] at h
    exact h
  have h1 (i : Fin k) : B.mulVec z i = -(A (W.pick i) p * v 0) := by
    have h : ∑ j, P i.succ j * v j = 0 := congrFun hv i.succ
    rw [Fin.sum_univ_succ] at h
    exact eq_neg_of_add_eq_zero_right h
  have he : Matrix.vecMul a B = fun j => A y (u j) :=
    funext fun j => (sub_eq_zero.mp (ha j)).symm
  have hs : ∑ j, A y (u j) * z j = -(∑ i, a i * A (W.pick i) p) * v 0 := by
    change (fun j => A y (u j)) ⬝ᵥ z = _
    rw [← he,← Matrix.dotProduct_mulVec]
    unfold dotProduct
    simp only [h1,mul_neg,Finset.sum_neg_distrib,neg_mul,Finset.sum_mul,mul_assoc]
  have hv₀ : v 0 = 0 := by
    apply (mul_eq_zero.mp (show W.residual y a p * v 0 = 0 from ?_)).resolve_left hp
    rw [residual,sub_mul,sub_eq_add_neg,← neg_mul,← hs]
    exact h0
  have hz : z = 0 := by
    apply hu
    rw [Matrix.mulVec_zero]
    funext i
    change B.mulVec z i = 0
    rw [h1,hv₀,mul_zero,neg_zero]
  funext j
  cases j using Fin.cases with
  | zero => exact hv₀
  | succ i => exact congrFun hz i

/-- Distinct available pivots on the two sides give a larger witness
with the new row selected in the first slot. -/
theorem extend (W : TwinMinor A k) {y : Y} {a b : Fin k → ℝ}
    (ha : ∀ i, W.residual y a (W.left i) = 0)
    (hb : ∀ i, W.residual y b (W.right i) = 0)
    {p q : Fin r} (hp : W.Outside p) (hq : W.Outside q) (hne : p ≠ q)
    (hl : W.residual y a p ≠ 0) (hr : W.residual y b q ≠ 0) :
    Nonempty (TwinMinor A (k+1)) := by
  let l : Fin (k+1) ↪ Fin r :=
    ⟨Fin.cons p W.left,Fin.cons_injective_iff.mpr ⟨hp.1,W.left.injective⟩⟩
  let t : Fin (k+1) ↪ Fin r :=
    ⟨Fin.cons q W.right,Fin.cons_injective_iff.mpr ⟨hq.2,W.right.injective⟩⟩
  refine ⟨⟨Fin.cons y W.pick,l,t,?_,W.pivot _ W.left_inj ha hl,
    W.pivot _ W.right_inj hb hr⟩⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact hne
  · next j => exact fun h => hp.2 ⟨j,h.symm⟩
  · next i => exact fun h => hq.1 ⟨i,h⟩
  · next i j => exact W.disjoint i j

/-- There are two possibilities. Elimination on the right can clear
every exterior coordinate, or elimination on the left leaves just
one possible exterior coordinate, fixed by a right pivot. -/
theorem exterior (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1))) (y : Y) :
    (∃ b, (∀ i, W.residual y b (W.right i) = 0) ∧
      ∀ q, W.Outside q → W.residual y b q = 0) ∨
    (∃ p, W.Outside p ∧ ∃ a, (∀ i, W.residual y a (W.left i) = 0) ∧
      ∀ q, W.Outside q → q ≠ p → W.residual y a q = 0) := by
  obtain ⟨b,hb⟩ := W.matching W.right W.right_inj y
  by_cases he : ∀ q, W.Outside q → W.residual y b q = 0
  · exact Or.inl ⟨b,hb,he⟩
  push Not at he
  obtain ⟨p,hp,hr⟩ := he
  obtain ⟨a,ha⟩ := W.matching W.left W.left_inj y
  right
  refine ⟨p,hp,a,ha,fun q hq hne => ?_⟩
  exact Classical.byContradiction fun hl => hn (W.extend ha hb hq hp hne hl hr)

end TwinMinor
end LogRank
