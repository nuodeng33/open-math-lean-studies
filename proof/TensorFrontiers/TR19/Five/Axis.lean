module

public import TensorFrontiers.TR19.Five.Kernel

/-! Pfaffian columns give a continuous choice of kernel on the rank-four locus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five

def axis (A : M) : Vec 5 := WithLp.toLp 2 (kernel A)

def op (A : M) := Matrix.toEuclideanLin (skew A)

theorem op_axis (A : M) : op A (axis A) = 0 := by
  apply WithLp.ofLp_injective 2
  exact kernel_mul A

theorem axis_ne {A : M} (h : kernel A ≠ 0) : axis A ≠ 0 :=
  fun he => h (congrArg WithLp.ofLp he)

theorem axis_smul (r : ℝ) (A : M) : axis (r • A) = r ^ 2 • axis A := by
  ext i
  simp [axis,kernel,pf,skew]
  ring

theorem axis_line {A : M} (h : kernel A ≠ 0) {x : Vec 5} (hx : op A x = 0) :
    ∃ a : ℝ, x = a • axis A := by
  have hy : skew A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
  obtain ⟨a,ha⟩ := spanning h hy
  exact ⟨a,WithLp.ofLp_injective 2 ha⟩

theorem op_alternating (A : M) (x y : Vec 5) :
    ⟪op A x,y⟫ = -⟪x,op A y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  change star y.ofLp ⬝ᵥ (skew A *ᵥ x.ofLp) = -(star (skew A *ᵥ y.ofLp) ⬝ᵥ x.ofLp)
  rw [star_trivial,star_trivial,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    show (skew A)ᵀ = -skew A by simp [skew], Matrix.neg_mulVec, neg_dotProduct]

theorem op_add (A B : M) (x : Vec 5) : op (A+B) x = op A x + op B x := by
  unfold op
  rw [show skew (A+B) = skew A + skew B by unfold skew; rw [Matrix.transpose_add]; abel]
  simp

theorem op_smul (r : ℝ) (A : M) (x : Vec 5) : op (r • A) x = r • op A x := by
  unfold op
  rw [show skew (r • A) = r • skew A by simp [skew,smul_sub]]
  simp

theorem cont_vec {ι : Type} [TopologicalSpace ι] {g : ι → Vec 5}
    (h : ∀ i, Continuous (fun t => g t i)) : Continuous g :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp
    (show Continuous (fun t => (g t).ofLp) from continuous_pi h)

theorem axis_continuous : Continuous axis := by
  apply cont_vec
  intro i
  simp only [axis, WithLp.ofLp_toLp, kernel, pf, skew, Matrix.sub_apply, Matrix.transpose_apply]
  fun_prop

theorem op_continuous {ι : Type} [TopologicalSpace ι] {A : ι → M}
    {x : ι → Vec 5} (ha : Continuous A) (hx : Continuous x) :
    Continuous (fun i => op (A i) (x i)) := by
  apply cont_vec
  intro j
  change Continuous fun i => ∑ k, skew (A i) j k * x i k
  simp only [skew, Matrix.sub_apply,Matrix.transpose_apply]
  fun_prop

end TensorFrontiers.TR19.Five
