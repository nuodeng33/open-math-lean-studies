module

public import RankCompetition.TR05.Cube

/-!
Split by the first binary coordinate. Both parallel slices carry
the original multi-affine chart, with separate coefficient projections.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

def cut (b : Bool) (l : List ℕ) : List ℕ :=
  (l.filter fun m => m.testBit 0 == b).map fun m => m/2

def project (b : Bool) : Ambient (d+1) →ₗ[ℝ] Ambient d where
  toFun f s :=
    if b then f (insert 0 (s.map (Fin.succEmb d))) else
      f (s.map (Fin.succEmb d)) - f (insert 0 (s.map (Fin.succEmb d)))
  map_add' u v := by ext s; cases b <;> simp;ring
  map_smul' c u := by ext s; cases b <;> simp [mul_sub]

def tail (x : Position (d+1)) (i : Fin d) := x i.succ
def bit (b : Bool) : ℝ := if b then 1 else 0
def weight (b : Bool) (a : ℝ) := if b then a else 1-a
def sign (b : Bool) : ℝ := if b then 1 else -1
def stack (b : Bool) (x : Position d) : Position (d+1) := Fin.cons (bit b) x

@[simp] theorem stack_zero (b : Bool) (x : Position d) : stack b x 0 = bit b := by simp [stack]
@[simp] theorem stack_tail (b : Bool) (x : Position d) : tail (stack b x) = x := by
  ext; simp [stack,tail]

@[simp] theorem weight_bit (b c : Bool) : weight b (bit c) = if b=c then 1 else 0 := by
  cases b <;> cases c <;> simp [weight,bit]

theorem project_val (b : Bool) (x : Position (d+1)) :
    project b ((cube (d+1)).val x) = weight b (x 0) • (cube d).val (tail x) := by
  ext s
  have he : 0 ∉ s.map (Fin.succEmb d) := by simp
  cases b <;> simp [project,cube,Chart.val,Chart.m,he,prod_map,tail,weight]
  ring

theorem project_vertex (b : Bool) (m : ℕ) :
    project b (vertex (d+1) m) = if m.testBit 0 = b then vertex d (m/2) else 0 := by
  have hz : point (binary (d+1) m) 0 = bit (m.testBit 0) := by simp [point,bit]
  have he : tail (point (binary (d+1) m)) = point (binary d (m/2)) := by
    ext i
    simp [point,tail,Nat.testBit_succ]
  rw [vertex,corner,project_val,hz,he,weight_bit]
  by_cases h : m.testBit 0 = b
  · simp [h,vertex,corner]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,zero_smul]

theorem project_fixed (b : Bool) {l : List ℕ} {x : Ambient (d+1)}
    (h : x ∈ fixed (d+1) l) : project b x ∈ fixed d (cut b l) := by
  suffices fixed (d+1) l ≤ (fixed d (cut b l)).comap (project b) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  change project b (vertex (d+1) m) ∈ fixed d (cut b l)
  rw [project_vertex]
  split
  · next e =>
    exact mem_fixed (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,by simp [e]⟩,rfl⟩)
  exact Submodule.zero_mem _

end RankCompetition.TR05.Binary
