module

public import PairBBound.Wedge
public import PairB.Main

/-! PAIR-CHARTS. The projective scalar and rank residual, minimized over a fixed compact real unit circle. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB

abbrev Angle := {a : ℝ × ℝ // a ∈ circle}
instance : CompactSpace Angle := isCompact_iff_compactSpace.mp circle_compact
instance : Nonempty Angle := ⟨⟨(1,0),by norm_num [circle]⟩⟩

def rankError (z : Data) (p q : ℝ) := wedge (x z) (hom z p q)
def cost (z : Data) (v : Angle) :=
  let p := v.1.1
  let q := v.1.2
  |q*z.2.1 2+p*z.1 4| + |q*z.2.1 3+p*z.1 7| + rankError z p q

def minimum (z : Data) := ⨅ v : Angle, cost z v

lemma cost_nonneg (z : Data) (v : Angle) : 0 ≤ cost z v :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (wedge_nonnegative _ _)

lemma cost_zero (z : Data) (v : Angle) : cost z v = 0 ↔ test z v.1.1 v.1.2 := by
  simp only [cost,rankError,add_eq_zero_iff_of_nonneg (add_nonneg (abs_nonneg _)
    (abs_nonneg _)) (wedge_nonnegative _ _),add_eq_zero_iff_of_nonneg (abs_nonneg (_ : ℝ))
    (abs_nonneg (_ : ℝ)),abs_eq_zero,wedge_zero,test,parallel,and_assoc]

lemma cont_wedge {α : Type*} [TopologicalSpace α] {x y : α → Column}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => wedge (x i) (y i)) := by
  apply Continuous.norm
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  simp only [minor]
  fun_prop

lemma cont_cost : Continuous (fun z : Data × Angle => cost z.1 z.2) := by
  have hx := cont_x (continuous_fst (X := Data) (Y := Angle))
  have hy := cont_hom (continuous_fst (X := Data) (Y := Angle))
    (continuous_snd.subtypeVal.fst) (continuous_snd.subtypeVal.snd)
  exact Continuous.add (by fun_prop) (cont_wedge hx hy)

lemma minimum_le (z : Data) (v : Angle) : minimum z ≤ cost z v :=
  ciInf_le ⟨0,by rintro _ ⟨a,rfl⟩;exact cost_nonneg z a⟩ v

lemma minimum_attained (z : Data) : ∃ v, minimum z = cost z v := by
  have hc : Continuous (cost z) := cont_cost.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  exact ⟨v,le_antisymm (minimum_le z v) (le_ciInf (fun a => hv (Set.mem_univ a)))⟩

theorem minimum_zero (z : Data) : minimum z = 0 ↔ criterion z := by
  rw [circle_iff]
  obtain ⟨v,hv⟩ := minimum_attained z
  constructor
  · intro h
    exact ⟨_,v.property,(cost_zero _ _).mp (hv.symm.trans h)⟩
  rintro ⟨a,ha,ht⟩
  exact le_antisymm ((minimum_le z ⟨a,ha⟩).trans_eq ((cost_zero _ _).mpr ht))
    ((cost_nonneg z v).trans_eq hv.symm)

end
end MultiplicationBudget.PairBBound
