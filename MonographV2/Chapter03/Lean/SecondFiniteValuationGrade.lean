import SecondGradeDivision
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 900000
variable {K Γ:Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Four genuine valuation classes in the original first-reflection
square-zero coefficient algebra. A is the small second direction, B the
possibly polar first-odd direction. The odd square is exactly zero. -/
def finiteValColor (V:Valuation K Γ) (A B:Γ) (j:ℕ) (z:DualNumber K):Prop:=
  match j%4 with
  | 0 => z.snd=0 ∧ V z.fst≤1
  | 1 => z.fst=0 ∧ V z.snd≤B
  | 2 => z.snd=0 ∧ V z.fst≤A
  | _ => z.fst=0 ∧ V z.snd≤A*B

private theorem mod4_split (j:ℕ):j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
@[local simp] private theorem finiteValFstMul (x y:DualNumber K):(x*y).fst=x.fst*y.fst:=rfl
@[local simp] private theorem finiteValSndMul (x y:DualNumber K):(x*y).snd=x.fst*y.snd+x.snd*y.fst:=rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Because A≤1, the original four-color filtration is closed under all
ring operations. B does not have to be integral. This captures all high
mixed bounds via monic division and avoids a giant expanded polynomial. -/
def secondFiniteValGrade (V:Valuation K Γ) (A B:Γ) (ha:A≤1):Grade (DualNumber K) where
  pure:=finiteValColor V A B
  zero j:=by
    rcases mod4_split j with h|h|h|h <;> simp [finiteValColor,h]
  one:=by simp [finiteValColor]
  add {j x y} hx hy:=by
    rcases mod4_split j with h|h|h|h <;>
      simp only [finiteValColor,h] at hx hy ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩ <;> rcases hy with ⟨hy0,hyv⟩ <;>
      exact ⟨by simp [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,hx0,hy0],
        V.map_add_le hxv hyv⟩
  neg {j x} hx:=by
    rcases mod4_split j with h|h|h|h <;>
      simp only [finiteValColor,h] at hx ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩ <;>
      exact ⟨by simp [TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,hx0],
        by simpa only [TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,V.map_neg] using hxv⟩
  mul {i j x y} hx hy:=by
    have haa:A*A≤1:=by simpa only [one_mul] using mul_le_mul ha ha zero_le zero_le
    have haaB:A*A*B≤B:=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right haa (show 0≤B from zero_le)
    rcases mod4_split i with hi|hi|hi|hi <;> rcases mod4_split j with hj|hj|hj|hj
    all_goals
      simp only [finiteValColor,hi,hj] at hx hy
      rw [finiteValColor,Nat.add_mod i j 4,hi,hj]
      norm_num
      rcases hx with ⟨hx0,hxv⟩
      rcases hy with ⟨hy0,hyv⟩
      constructor
      · simp [finiteValFstMul,finiteValSndMul,hx0,hy0]
      · simp (config := { failIfUnchanged := false }) only
          [finiteValFstMul,finiteValSndMul,hx0,hy0,zero_mul,mul_zero,zero_add,add_zero,map_zero]
        all_goals
          first
          | exact zero_le
          | try rw [map_mul]
            all_goals
              have hm:=mul_le_mul hxv hyv zero_le zero_le
              first
              | simpa only [one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using hm
              | exact hm.trans haa
              | exact (show _≤A*A*B by simpa only [mul_comm,mul_left_comm,mul_assoc] using hm).trans haaB
  period {i j x} h hx:=by simpa only [finiteValColor,←h] using hx

#print axioms secondFiniteValGrade
end
end MultiplicationBudget.BReflection.Semilinear
