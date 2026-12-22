module

public import StructureCompetition.BinaryMode.SkewAxes

/-! The normalized sum and difference frames of the two binary legs. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

def halfRoot : ℝ := (Real.sqrt 2)⁻¹

theorem half_root_sq : halfRoot^2=1/2 := by
  rw [halfRoot,inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem half_root_pos : 0<halfRoot := by unfold halfRoot;positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {a b : ι → E}

def sumDir (a b : ι → E) (i : ι) := halfRoot • (a i+b i)
def diffDir (a b : ι → E) (i : ι) := halfRoot • (a i-b i)

theorem twin_orthogonal (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b)
    (ho : ∀ i j, ⟪a i,b j⟫=0) :
    Orthonormal ℝ (sumDir a b) ∧ Orthonormal ℝ (diffDir a b) ∧
    ∀ i j, ⟪sumDir a b i,diffDir a b j⟫=0 := by
  classical
  have oh (i j) : ⟪b i,a j⟫=0 := (real_inner_comm _ _).trans (ho _ _)
  rw [orthonormal_iff_ite,orthonormal_iff_ite]
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩ <;>
    simp only [sumDir,diffDir,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,ho,oh,
      orthonormal_iff_ite.mp ha,orthonormal_iff_ite.mp hb] <;>
    linarith only [congrArg (fun s : ℝ => s*(if i=j then 1 else 0)) half_root_sq]

theorem twin_perp {x : E} (i : ι) (hp : ⟪sumDir a b i,x⟫=0)
    (hm : ⟪diffDir a b i,x⟫=0) : ⟪a i,x⟫=0 ∧ ⟪b i,x⟫=0 := by
  rw [sumDir,real_inner_smul_left,inner_add_left] at hp
  rw [diffDir,real_inner_smul_left,inner_sub_left] at hm
  have e := (mul_eq_zero.mp hp).resolve_left half_root_pos.ne'
  have e' := (mul_eq_zero.mp hm).resolve_left half_root_pos.ne'
  constructor <;> linarith only [e,e']

theorem twin_difference (a b : ι → E) (i : ι) (x : E) :
    ⟪sumDir a b i,x⟫^2-⟪diffDir a b i,x⟫^2=2*⟪a i,x⟫*⟪b i,x⟫ := by
  rw [sumDir,diffDir,real_inner_smul_left,real_inner_smul_left,inner_add_left,inner_sub_left,
    mul_pow,mul_pow,half_root_sq]
  ring

namespace SkewSet
variable {n d : ℕ} {K : Vec n →L[ℝ] Vec n} (P : SkewSet K d)

def fstLeg (i) := standard 2 0 ⊗ₜ[ℝ] P.left i
def sndLeg (i) := standard 2 1 ⊗ₜ[ℝ] P.right i
def high := sumDir P.fstLeg P.sndLeg
def low := diffDir P.fstLeg P.sndLeg

theorem frames :
    Orthonormal ℝ P.high ∧ Orthonormal ℝ P.low ∧ ∀ i j, ⟪P.high i,P.low j⟫=0 := by
  apply twin_orthogonal
  · rw [orthonormal_iff_ite]
    intro i j
    rw [fstLeg,fstLeg,TensorProduct.inner_tmul,standard_inner,ite_eq_left rfl,
      one_mul,orthonormal_iff_ite.mp P.left_orthonormal]
  · rw [orthonormal_iff_ite]
    intro i j
    rw [sndLeg,sndLeg,TensorProduct.inner_tmul,standard_inner,ite_eq_left rfl,
      one_mul,orthonormal_iff_ite.mp P.right_orthonormal]
  · intro i j
    rw [fstLeg,sndLeg,TensorProduct.inner_tmul,standard_inner,ite_eq_right (by decide),zero_mul]

end SkewSet

end
end StructureCompetition.BinaryMode
