module

public import StructureCompetition.BinaryMode.SkewBuild

/-! Each complete skew plane contributes two singular directions at the same value. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

abbrev Twins (d : ℕ) := Fin d ⊕ Fin d

theorem twins_card (d : ℕ) : Fintype.card (Twins d)=2*d := by simp [Twins,two_mul]

variable {n d : ℕ} {K : Vec n →L[ℝ] Vec n}

namespace SkewSet

variable (P : SkewSet K d)

def left : Twins d → Vec n := Sum.elim P.v (fun i => -P.u i)
def right : Twins d → Vec n := Sum.elim P.u P.v
def value : Twins d → ℝ := Sum.elim P.s P.s
def cost := ∑ i, (1-P.value i)

theorem nonneg (i) : 0≤P.value i := by
  cases i <;> exact P.pos.trans (P.lower _)

theorem le_one (i) : P.value i≤1 := by cases i <;> exact P.bound _

theorem lower_value (i) : P.τ≤P.value i := by cases i <;> exact P.lower _

theorem right_orthonormal : Orthonormal ℝ P.right := perpendicular_union P.hu P.hv P.ho

theorem left_orthonormal : Orthonormal ℝ P.left := by
  have hu : Orthonormal ℝ (fun i => -P.u i) := by
    constructor
    · intro i
      rw [norm_neg,P.hu.1]
    intro i j ne
    rw [inner_neg_left,inner_neg_right,P.hu.2 ne,neg_zero,neg_zero]
  apply perpendicular_union P.hv hu
  intro i j
  rw [inner_neg_right,real_inner_comm,P.ho,neg_zero]

theorem k_right (i) : K (P.right i)=P.value i • P.left i := by
  cases i <;> simp [right,value,left,P.ku,P.kv]

theorem k_left (i) : K (P.left i)=-(P.value i • P.right i) := by
  cases i <;> simp [right,value,left,P.ku,P.kv]

theorem cost_nonneg : 0≤P.cost :=
  Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (P.le_one i))

theorem cost_bound (i) : 1-P.value i ≤ P.cost :=
  Finset.single_le_sum (fun i _ => sub_nonneg.mpr (P.le_one i)) (Finset.mem_univ i)

theorem cost_pair (hd : 0<d) : 2*(1-P.τ)≤P.cost := by
  obtain ⟨i,hi⟩ := P.attains hd
  have h : 1-P.s i ≤ ∑ j, (1-P.s j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (P.bound j)) (Finset.mem_univ i)
  simp only [cost,Twins,Fintype.sum_sum_type,value,Sum.elim_inl,Sum.elim_inr]
  linarith only [hi,h]

theorem rest_left {x : Vec n} (hx : ∀ i, ⟪P.left i,x⟫=0) : x∈P.rest := by
  apply (P.rest_iff _).mpr
  refine ⟨fun i => ?_,fun i => hx (.inl i)⟩
  have h := hx (.inr i)
  change ⟪-P.u i,x⟫=0 at h
  simpa only [inner_neg_left,neg_eq_zero] using h

theorem rest_right {x : Vec n} (hx : ∀ i, ⟪P.right i,x⟫=0) : x∈P.rest :=
  (P.rest_iff _).mpr ⟨fun i => hx (.inl i),fun i => hx (.inr i)⟩

end SkewSet

end
end StructureCompetition.BinaryMode
