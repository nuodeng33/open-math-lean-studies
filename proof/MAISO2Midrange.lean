module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

/-! Theorem 2, graphwise geometry. Tables use one Bernoulli parameter
per CPT row. The metric is the finite sup metric; a center need not be
a member of the admissible compact subclass. -/
open Set MeasureTheory
open scoped BigOperators Classical
namespace MAIS.O2.Radius
noncomputable section

abbrev Table (K : Type) := ↥(Icc (0 : K → ℝ) 1)
variable {K : Type} [Fintype K]

theorem table_dist (x y : Table K) : dist x y ≤ 1 := by
  change dist x.val y.val ≤ 1
  apply (dist_pi_le_iff zero_le_one).mpr
  intro j
  have hx : x.val j ∈ Icc (0:ℝ) 1 := ⟨x.property.1 j,x.property.2 j⟩
  have hy : y.val j ∈ Icc (0:ℝ) 1 := ⟨y.property.1 j,y.property.2 j⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem width_le (C : Set (Table K)) : Metric.diam C ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one (fun x _ y _ => table_dist x y)

theorem corners {C : Set (Table K)} (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ a ∈ C, ∃ b ∈ C, dist a b = Metric.diam C := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hmax⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn)
    (show Continuous (fun z : Table K × Table K => dist z.1 z.2) by fun_prop).continuousOn
  exact ⟨a,ha,b,hb,le_antisymm (Metric.dist_le_diam_of_mem hc.isBounded ha hb)
    (Metric.diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy =>
      hmax (show (x,y) ∈ C ×ˢ C from ⟨hx,hy⟩)))⟩

theorem midrange {C : Set (Table K)} (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ z : Table K, ∀ x ∈ C, dist z x ≤ Metric.diam C / 2 := by
  have hcoord (j : K) : Continuous (fun x : Table K => x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  choose lo hlo hmin using fun j => hc.exists_isMinOn hn (hcoord j).continuousOn
  choose hi hhi hmax using fun j => hc.exists_isMaxOn hn (hcoord j).continuousOn
  let v := fun j => ((lo j).val j + (hi j).val j)/2
  have hv (j : K) : v j ∈ Icc (0:ℝ) 1 := by
    have h (x : Table K) : x.val j ∈ Icc (0:ℝ) 1 := ⟨x.property.1 j,x.property.2 j⟩
    unfold v
    constructor <;> linarith [(h (lo j)).1,(h (lo j)).2,(h (hi j)).1,(h (hi j)).2]
  refine ⟨⟨v,fun j => (hv j).1,fun j => (hv j).2⟩,?_⟩
  intro x hx
  change dist v x.val ≤ Metric.diam C / 2
  apply (dist_pi_le_iff (div_nonneg Metric.diam_nonneg (by norm_num))).mpr
  intro j
  have hl : (lo j).val j ≤ x.val j := hmin j hx
  have hu : x.val j ≤ (hi j).val j := hmax j hx
  have hd₀ := Metric.dist_le_diam_of_mem hc.isBounded (hhi j) (hlo j)
  have hd := (dist_le_pi_dist (hi j).val (lo j).val j).trans hd₀
  rw [Real.dist_eq] at hd
  rw [Real.dist_eq,abs_le]
  unfold v
  constructor <;> linarith [le_abs_self ((hi j).val j - (lo j).val j)]

theorem pair_subset {C : Set (Table K)} (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, Metric.diam ({x,y} : Set (Table K)) = Metric.diam C := by
  obtain ⟨x,hx,y,hy,he⟩ := corners hc hn
  have h : ({x,y} : Set (Table K)) ⊆ C := by
    intro z hz
    rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl <;> assumption
  exact ⟨x,hx,y,hy,le_antisymm (Metric.diam_mono h hc.isBounded)
    (he ▸ Metric.dist_le_diam_of_mem ((isCompact_singleton (x:=y)).insert x).isBounded
      (by simp) (by simp))⟩

#print axioms midrange
#print axioms pair_subset

end
end MAIS.O2.Radius
