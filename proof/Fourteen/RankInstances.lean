module

public import Fourteen.Rank

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Support
open scoped Classical

def data13 : Extracts Thirteen.onFace where
  pts := Thirteen.slot
  forms := Thirteen.row
  agree := by decide
  seven p L h := Thirteen.Pattern.seven (p := p) (L := L) h

open Thirteen.Repair in
private theorem six13 (K : Subfield ℝ) :
    ∃ M : Table 21 13, (∀ f i, M f i ∈ K) ∧ Fits Thirteen.onFace M ∧ M.rank ≤ 6 := by
  let M : Table 21 13 := Matrix.of fun f i ↦ L f (p i) - cost f i
  refine ⟨M, ?_, repaired, ?_⟩
  · intro f i
    change L f (p i) - cost f i ∈ K
    rw [eval]
    exact K.sub_mem (K.intCast_mem _) (K.intCast_mem _)
  · apply repair_rank p L (fun f ↦ if f = 3 then 1 else 0)
      (fun i ↦ if i = 12 then 1 else 0)
    intro f i
    by_cases hf : f = 3 <;> by_cases hi : i = 12 <;> simp [M, cost, hf, hi]

theorem minimum13 (K : Subfield ℝ) :
    IsLeast (ranks Thirteen.onFace K) (if Real.sqrt 5 ∈ K then 5 else 6) :=
  data13.exact_min K (Thirteen.field_pairing K) (six13 K)

def data14 : Extracts Fourteen.onFace where
  pts := id
  forms := id
  agree := by decide
  seven p L h := Fourteen.Pattern.seven (p := p) (L := L) h

open Fourteen.Repair in
private theorem six14 (K : Subfield ℝ) :
    ∃ M : Table 20 14, (∀ f i, M f i ∈ K) ∧ Fits Fourteen.onFace M ∧ M.rank ≤ 6 := by
  let M : Table 20 14 := Matrix.of fun f i ↦ L f (p i) - cost f i
  refine ⟨M, ?_, repaired, ?_⟩
  · intro f i
    change L f (p i) - cost f i ∈ K
    rw [eval]
    exact K.sub_mem (K.intCast_mem _) (K.intCast_mem _)
  · apply repair_rank p L (fun f ↦ if f = 16 then 2 else 0)
      (fun i ↦ if i = 13 then 1 else 0)
    intro f i
    by_cases hf : f = 16 <;> by_cases hi : i = 13 <;> simp [M, cost, hf, hi]

theorem minimum14 (K : Subfield ℝ) :
    IsLeast (ranks Fourteen.onFace K) (if Real.sqrt 5 ∈ K then 5 else 6) :=
  data14.exact_min K (Fourteen.field_pairing K) (six14 K)

end Fourteen.Support
