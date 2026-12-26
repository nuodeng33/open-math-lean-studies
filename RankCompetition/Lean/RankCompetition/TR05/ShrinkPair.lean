module

public import RankCompetition.TR05.Confluent

/-!
Replace the displacement of a single pair by t times its original
value. The other columns and their tags are literally unchanged.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable [Fintype K] [Fintype Q] {S : Finset P} {i : P} {z : Nodes P Y K}

def scaled (i : P) (z : Nodes P Y K) (t : ℝ) : Nodes P Y K :=
  (Function.update z.1 i ((z.1 i).1,t • (z.1 i).2),z.2)

def opening (S : Finset P) (i : P) (z : Nodes P Y K) (t : ℝ) :
    Weights P Y K →ₗ[ℝ] (Q → ℝ) × (P → ℝ) :=
  augmented C (S.erase i) (scaled i z t)

omit [Fintype K] [Fintype Q] in
theorem local_pair (S : Finset P) (i : P) (z : Nodes P Y K) (t : ℝ) (u : Duo K) :
    (splitpair C ((z.1 i).1,t • (z.1 i).2) u,0) ∈ (opening C S i z t).range := by
  refine ⟨(Pi.single i u,0),?_⟩
  rw [opening,augmented_apply,columns_apply,sum_eq_single i]
  · refine Prod.ext ?_ ?_
    · simp [block,scaled]
    ext j
    by_cases h : j=i <;> simp [marks,h]
  · intro j _ hj; simp [hj]
  · simp

omit [Fintype K] [Fintype Q] in
theorem other_columns (hi : i ∈ S) (z : Nodes P Y K) (t : ℝ) (w : Weights P Y K) :
    (columns C S z w - doublet C (z.1 i) (w.1 i),marks (S.erase i) w) ∈
      (opening C S i z t).range := by
  let r : Weights P Y K := (Function.update w.1 i 0,w.2)
  refine ⟨r,?_⟩
  rw [opening,augmented_apply]
  apply Prod.ext
  · rw [columns_apply,columns_apply,← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase (s:=univ) (f:=fun j => block C S z j (w.1 j)) (mem_univ i)]
    have he : (∑ j ∈ univ.erase i, block C (S.erase i) (scaled i z t) j (r.1 j)) =
        ∑ j ∈ univ.erase i, block C S z j (w.1 j) := by
      refine sum_congr rfl fun j hj => ?_
      simp [block,scaled,r,(mem_erase.mp hj).1]
    rw [he]
    simp only [r,Function.update_self,map_zero,zero_add,
      show block C S z i = doublet C (z.1 i) from ite_eq_left hi,scaled]
    abel
  ext j
  by_cases h : j=i <;> simp [marks,r,h]

end RankCompetition.TR05.Confluence
