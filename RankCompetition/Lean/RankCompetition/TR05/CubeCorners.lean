module

public import RankCompetition.TR05.CubeAxisLimits

/-!
Corners of weight at most two from polar terms, and corners
obtained by flipping one bit of an ordinary center.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open RankCompetition.TR05.Confluence Filter
open scoped Topology
variable (a b c : Fin d) (base : Fin k → Row d)

def around (d m : ℕ) : List ℕ := m :: (List.range d).map fun t => m ^^^ 2^t

theorem star {i : Fin k} {m u : ℕ} (he : base i = binary d m) (h : u ∈ around d m) (t : ℝ) :
    vertex d u ∈ (frame a b c base t).range := by
  rcases List.mem_cons.mp h with rfl|h
  · rw [vertex,← he]
    exact corner_mem ..
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  refine near_corner a b c base t i ⟨j,List.mem_range.mp hj⟩ ?_
  intro q hq
  have hne : j ≠ q.val := fun h => hq (Fin.ext h.symm)
  simp only [he,in_binary,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false hne,
    Bool.xor_false]

theorem first_mem (t : ℝ) :
    (cube d).val 0 ∈ (frame a b c base t).range := by
  simpa [tang] using origin_mem a b c base t (1,0)

theorem singleton_mem (t : ℝ) (i : Fin d) :
    (cube d).der 0 (axis i) ∈ (frame a b c base t).range := by
  simpa [tang] using origin_mem a b c base t (0,axis i)

theorem vertex_zero (t : ℝ) : vertex d 0 ∈ (frame a b c base t).range := by
  have h : point (binary d 0) = 0 := by ext; simp [point]
  rw [vertex,corner,h]
  exact first_mem ..

theorem vertex_single (t : ℝ) (i : Fin d) :
    vertex d (2^i.val) ∈ (frame a b c base t).range := by
  have h : point (binary d (2^i.val)) = (0 : Position d) + step i 1 := by
    ext j
    simp [point,step,Pi.single_apply,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  rw [vertex,corner,h,change]
  exact Submodule.add_mem _ (first_mem ..) (singleton_mem a b c base t i)

theorem base_part (i j : Fin d) (t : ℝ) :
    (cube d).val 0 + (cube d).der 0 (axis i) + (cube d).der 0 (axis j) ∈
      (frame a b c base t).range :=
  Submodule.add_mem _ (Submodule.add_mem _ (first_mem ..) (singleton_mem a b c base t i))
    (singleton_mem a b c base t j)

theorem pair_iff (i j : Fin d) (h : i ≠ j) (t : ℝ) :
    corner {i,j} ∈ (frame a b c base t).range ↔
      cross i j ∈ (frame a b c base t).range := by
  rw [second i j h,← add_assoc]
  exact Submodule.add_mem_iff_right _ (base_part ..)

theorem pair_limit (i j : Fin d) (h : i ≠ j)
    (he : cross i j ∈ attainable (frame a b c base)) :
    corner {i,j} ∈ attainable (frame a b c base) := by
  rw [second i j h,← add_assoc]
  exact Submodule.add_mem _ (steady (base_part a b c base i j)) he

end RankCompetition.TR05.Binary
