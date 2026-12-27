module
public import SecondPoleLinkPeakDirectionRequirements
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-! Seven tests use the same eleven equations. The two inverse tests for b−7
and r suffice for the other five over arbitrary extensions of the prime field. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
open MultiplicationBudget.BReflection
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

namespace Common
open Residue

variable {K : Type} [Field K] [Algebra (ZMod 31) K]

def coreRows : List ℕ := orig272.take 11

def vanishes (x : ℕ → K) : Prop :=
  ∀ u∈coreRows,evalSPoly 10 x (unpackSPoly 2502 u)=0

theorem unchanged : coreRows.all (fun u => bounded 9 (unpackSPoly 2502 u))=true := by
  decide +kernel

omit [Algebra (ZMod 31) K] in
theorem change_last (x y : ℕ → K) (h : vanishes x) (e : ∀ i<9,y i=x i) :
    vanishes y := by
  intro u hu
  have hu' := List.all_eq_true.mp unchanged u hu
  rw [extend_rows x y 9 e _ hu',←extend_rows x x 9 (fun _ _ => rfl) _ hu']
  exact h u hu

theorem char_eq : (31 : K)=0 := by
  have h : (31:ZMod 31)=0 := by decide +kernel
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 31) K) h

theorem pin272 (cert : Need272) (x : ℕ → K) (ha : vanishes x) : x 6=7 := by
  by_contra hn
  have hz : (x 6-7)≠0 := sub_ne_zero.mpr hn
  let y (i : ℕ) := if i=9 then (x 6-7)⁻¹ else x i
  have e (i : ℕ) (hi : i<9) : y i=x i := ite_eq_right (by omega)
  have hy := change_last x y ha e
  have inv : (y 6-7)*y 9=1 := by
    rw [e 6 (by decide)]
    exact mul_inv_cancel₀ hz
  have last : orig272=coreRows++[0x8001000000000010800000000000018000000000000001e] := by decide +kernel
  apply cert y
  intro u hu
  rw [last,List.mem_append,List.mem_singleton] at hu
  rcases hu with hu|rfl
  · exact hy u hu
  have h : unpackSPoly 2502 0x8001000000000010800000000000018000000000000001e=[(0,30),(35184372088832,24),(35185445830656,1)] := by decide +kernel
  rw [h]
  norm_num [evalSPoly,evalMKey]
  have hc : (31:K)=0 := char_eq
  linear_combination inv + (1+y 9)*hc

theorem pin275 (cert : Need275) (x : ℕ → K) (ha : vanishes x) : x 8=0 := by
  by_contra hn
  have hz : x 8≠0 := hn
  let y (i : ℕ) := if i=9 then (x 8)⁻¹ else x i
  have e (i : ℕ) (hi : i<9) : y i=x i := ite_eq_right (by omega)
  have hy := change_last x y ha e
  have inv : y 8*y 9=1 := by
    rw [e 8 (by decide)]
    exact mul_inv_cancel₀ hz
  have last : orig275=coreRows++[0x840000000000001000000000000001e] := by decide +kernel
  apply cert y
  intro u hu
  rw [last,List.mem_append,List.mem_singleton] at hu
  rcases hu with hu|rfl
  · exact hy u hu
  have h : unpackSPoly 2502 0x840000000000001000000000000001e=[(0,30),(36283883716608,1)] := by decide +kernel
  rw [h]
  norm_num [evalSPoly,evalMKey]
  have hc : (31:K)=0 := char_eq
  linear_combination inv + hc

#print axioms coreRows
#print axioms vanishes
#print axioms unchanged
#print axioms change_last
#print axioms char_eq
#print axioms pin272
#print axioms pin275
end Common
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
