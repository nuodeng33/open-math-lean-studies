import Centers481
import Mathlib.Topology.Order.Lattice

/-! The least barycentric ratio determines the boundary hit on a ray. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

variable (r : Mark481 V) (c x : Plane)
local notation "b" => bary481 r

def weight481 : ℝ :=
  (face481 (b c)).inf' (face_ne481 (bary_simplex481 r c)) (fun i => b x i / b c i)

theorem continuous_weight481 : Continuous (weight481 r c) := by
  have H (i : V) : Continuous (fun y : Plane => b y i / b c i) :=
    ((continuous_apply i).comp (continuous_bary481 r)).div_const _
  exact Continuous.finset_inf'_apply
    (f:=fun i (y : Plane) => b y i / b c i) (face_ne481 (bary_simplex481 r c)) (fun i _ => H i)

theorem weight_nonneg481 : 0 ≤ weight481 r c x := by
  apply Finset.le_inf'
  intro i _
  exact div_nonneg ((bary_simplex481 r x).1 i) ((bary_simplex481 r c).1 i)

theorem weight_le481 (i : V) : weight481 r c x * b c i ≤ b x i := by
  by_cases h : i ∈ face481 (b c)
  · exact (le_div_iff₀ (mem_face481.mp h)).mp (Finset.inf'_le _ h)
  rw [face_zero481 (bary_simplex481 r c) h,mul_zero]
  exact (bary_simplex481 r x).1 i

theorem weight_lt481 (ne : x ≠ c) : weight481 r c x < 1 := by
  by_contra! e
  have le (i : V) (_ : i ∈ Finset.univ) : b c i ≤ b x i :=
    (le_mul_of_one_le_left ((bary_simplex481 r c).1 i) e).trans (weight_le481 r c x i)
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp
    ((bary_simplex481 r c).2.trans (bary_simplex481 r x).2.symm)
  exact ne (bary_injective481 r (funext fun i => (eq i (Finset.mem_univ _)).symm))

theorem weight_hit481 :
    ∃ i ∈ face481 (b c), weight481 r c x * b c i = b x i := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_inf'
    (face_ne481 (bary_simplex481 r c)) (fun i => b x i / b c i)
  exact ⟨i,hi,(eq_div_iff (mem_face481.mp hi).ne').mp e⟩

theorem weight_off481 (h : ¬footprint481 r c ⊆ footprint481 r x) :
    weight481 r c x = 0 := by
  by_contra ne
  have pos := lt_of_le_of_ne (weight_nonneg481 r c x) (Ne.symm ne)
  apply h
  intro i hi
  exact mem_face481.mpr ((mul_pos pos (mem_face481.mp hi)).trans_le (weight_le481 r c x i))

def ray481 (t : unitInterval) (i : V) :=
  (b x i - (t : ℝ) * weight481 r c x * b c i) / (1 - (t : ℝ) * weight481 r c x)

theorem ray_scale481 (t : unitInterval) (ne : x ≠ c) :
    0 < 1 - (t : ℝ) * weight481 r c x :=
  sub_pos.mpr ((mul_le_of_le_one_left (weight_nonneg481 r c x) t.property.2).trans_lt
    (weight_lt481 r c x ne))

theorem ray_valid481 (t : unitInterval) (ne : x ≠ c) : normalized481 (ray481 r c x t) := by
  have p := ray_scale481 r c x t ne
  constructor
  · intro i
    refine div_nonneg (sub_nonneg.mpr (le_trans ?_ (weight_le481 r c x i))) p.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (weight_nonneg481 r c x) t.property.2)
      ((bary_simplex481 r c).1 i)
  simp only [ray481,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    (bary_simplex481 r x).2,(bary_simplex481 r c).2,mul_one]
  exact div_self p.ne'

theorem ray_face481 (t : unitInterval) (ne : x ≠ c) :
    face481 (ray481 r c x t) ⊆ footprint481 r x := by
  intro i hi
  rw [mem_face481] at hi
  have e : 0 < b x i - (t : ℝ) * weight481 r c x * b c i :=
    (div_pos_iff_of_pos_right (ray_scale481 r c x t ne)).mp hi
  exact mem_face481.mpr ((mul_nonneg (mul_nonneg t.property.1 (weight_nonneg481 r c x))
    ((bary_simplex481 r c).1 i)).trans_lt (sub_pos.mp e))

theorem ray_away481 (t : unitInterval) (ne : x ≠ c) : ray481 r c x t ≠ b c := by
  intro e
  apply ne
  apply bary_injective481 r
  ext i
  have h := (div_eq_iff (ray_scale481 r c x t ne).ne').mp (congrFun e i)
  linear_combination h

theorem ray_miss481 : ¬footprint481 r c ⊆ face481 (ray481 r c x 1) := by
  intro e
  obtain ⟨i,hi,h⟩ := weight_hit481 r c x
  have p : 0 < ray481 r c x 1 i := mem_face481.mp (e hi)
  simp [ray481,h] at p

#print axioms continuous_weight481
#print axioms weight_lt481
#print axioms weight_off481
#print axioms ray_valid481
#print axioms ray_face481
#print axioms ray_away481
#print axioms ray_miss481
end
end MultiplicationBudget.DropUnion.Twisted481
