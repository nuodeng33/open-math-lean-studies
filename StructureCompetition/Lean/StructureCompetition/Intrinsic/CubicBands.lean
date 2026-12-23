module

public import StructureCompetition.Intrinsic.UniformCubic

/-! The three actual robust components have the prescribed closed outputs and positive fixed error. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace TurningCubic
open RealProjection SemiGeometry Metric Presentations

def bands (r : ℝ) : Fin 3 → Set ℝ := ![Iio (-r),Ioo (-r) r,Ioi r]

lemma split {r a : ℝ} (hp : 0 < r)
    (h : robustLocus (out a) = ({-r,r} : Set ℝ)ᶜ) :
    Partition (out a) (bands r) := by
  have lt : -r < r := by linarith
  constructor
  · intro i
    fin_cases i
    · exact isOpen_Iio
    · exact isOpen_Ioo
    exact isOpen_Ioi
  · intro i
    fin_cases i
    · exact isConnected_Iio
    · exact isConnected_Ioo lt
    exact isConnected_Ioi
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    fin_cases i <;> fin_cases j <;> simp [bands] at ne hx hy <;> linarith
  rw [h]
  ext x
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,mem_iUnion]
  constructor
  · intro avoid
    rcases lt_trichotomy x (-r) with lo|eq|gt
    · exact ⟨0,lo⟩
    · exact False.elim (avoid (Or.inl eq))
    rcases lt_trichotomy x r with lo|eq|hi
    · exact ⟨1,gt,lo⟩
    · exact False.elim (avoid (Or.inr eq))
    exact ⟨2,hi⟩
  rintro ⟨i,hi⟩ (eq|eq) <;> fin_cases i <;> simp [bands] at hi <;> linarith

lemma unit_tests : IsCompact ({-1,1} : Set ℝ) ∧ ({-1,1} : Set ℝ).Nonempty :=
  ⟨((Set.finite_singleton _).insert _).isCompact,⟨-1,by simp⟩⟩

theorem perturbed {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let r := Real.sqrt (a/3)
    let b := 2*r^3
    let K : Set ℝ := {-1,1}
    Partition (out a) (bands r) ∧
      closure (out a '' bands r 0) = Iic b ∧ closure (out a '' bands r 1) = Icc (-b) b ∧
      closure (out a '' bands r 2) = Ici (-b) ∧
      W_inf_R (out a) K = 0 ∧ W_R (out a) K 1 = 1-b ∧ 0 < 1-b := by
  intro r b K
  obtain ⟨_,hr,h₀,h₁,h₂,hinf,hw,_⟩ := cubic_perturbation_counterexample ha ha'
  have hp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have p := split hp (a := a) hr
  obtain ⟨finite,adaptive⟩ := p.errors unit_tests.1 unit_tests.2
  have eq : (fun i => out a '' bands r i) =
      ![out a '' Iio (-r),out a '' Ioo (-r) r,out a '' Ioi r] := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at finite adaptive
  refine ⟨p,h₀,h₁,h₂,adaptive.trans hinf,(finite 1 le_rfl).trans hw,?_⟩
  have hr2 : r^2 = a/3 := Real.sq_sqrt (by positivity)
  have hr1 : r < 1 := by nlinarith
  unfold b
  nlinarith [pow_pos hp 2,mul_lt_mul_of_pos_right hr1 (pow_pos hp 2)]

end TurningCubic

end
end StructureCompetition.Intrinsic
