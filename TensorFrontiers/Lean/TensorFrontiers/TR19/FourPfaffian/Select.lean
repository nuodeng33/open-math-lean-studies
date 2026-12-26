module

public import TensorFrontiers.TR19.Hopf.Many.Statement
public import TensorFrontiers.TR19.FourPfaffian.Axes
public import TensorFrontiers.TR19.FourPfaffian.Cubic
public import TensorFrontiers.TR19.FourPfaffian.Matrix

/-! Select four disjoint pairs out of a rectangular array of nine
matrix slices. The signs of their Pfaffians are the four separate
characters of the domain. The other two equations enforce orthogonality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourPfaffian

open Pencil Reduction Hopf

variable {p : ℕ} (T : Tensor ![3,3,6,p])

/-- Two equations for the axes and one for each of the four pairs. -/
def tests (x u y v : Axis) : Fin 6 → ℝ :=
  ![x ⬝ᵥ u, y ⬝ᵥ v,
    pf (block T x y * (block T x (normal y v))ᵀ),
    pf (block T u v * (block T u (normal y v))ᵀ),
    pf (block T u y * (block T (normal x u) y)ᵀ),
    pf (block T x v * (block T (normal x u) v)ᵀ)]

def plane (x : Point 2) : Axis := Fin.cases 0 x

private theorem plane_neg (x : Point 2) : plane (-x) = -plane x := by
  funext i
  cases i using Fin.cases <;> simp [plane]

private theorem plane_ne {x : Point 2} (h : x ≠ 0) : plane x ≠ 0 :=
  fun e => h (funext fun i => congrFun e i.succ)

private theorem plane_cont : Continuous plane := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · exact continuous_const
  exact continuous_apply _

def sizes : Fin 4 → ℕ := ![2,3,2,3]

def rules : Fin 6 → Many.Rule 4 :=
  ![![true,true,false,false],![false,false,true,true],
    ![false,false,false,true],![false,false,true,false],
    ![true,false,false,false],![false,true,false,false]]

set_option maxHeartbeats 1800000 in
theorem coefficient : Many.coeff (List.ofFn rules) (fun i => sizes i - 1) = 1 := by
  decide +kernel

def system (w : Many.Inputs sizes) : Point 6 :=
  tests T (plane (w 0)) (w 1) (plane (w 2)) (w 3)

private theorem dot_cont {ι : Type} [TopologicalSpace ι] {x y : ι → Axis}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => x t ⬝ᵥ y t := by
  unfold dotProduct
  fun_prop

private theorem pair_cont {ι : Type} [TopologicalSpace ι] {a b : ι → Block p}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => pf (a t * (b t)ᵀ) := by
  apply pf_continuous.comp
  fun_prop

theorem system_cont : Continuous (system T) := by
  have hx : Continuous fun w : Many.Inputs sizes => plane (w 0) :=
    plane_cont.comp (continuous_apply 0)
  have hu : Continuous fun w : Many.Inputs sizes => (w 1 : Axis) := continuous_apply 1
  have hy : Continuous fun w : Many.Inputs sizes => plane (w 2) :=
    plane_cont.comp (continuous_apply 2)
  have hv : Continuous fun w : Many.Inputs sizes => (w 3 : Axis) := continuous_apply 3
  have ht := normal_cont hx hu
  have hs := normal_cont hy hv
  apply continuous_pi
  intro i
  fin_cases i
  · exact dot_cont hx hu
  · exact dot_cont hy hv
  · exact pair_cont (block_cont T hx hy) (block_cont T hx hs)
  · exact pair_cont (block_cont T hu hv) (block_cont T hu hs)
  · exact pair_cont (block_cont T hu hy) (block_cont T ht hy)
  exact pair_cont (block_cont T hx hv) (block_cont T ht hv)

private theorem neg_x (x y : Axis) : block T (-x) y = -block T x y := by
  simpa using block_x T x y (-1)

private theorem neg_y (x y : Axis) : block T x (-y) = -block T x y := by
  simpa using block_y T x y (-1)

set_option maxHeartbeats 2600000 in
private theorem raw_sign (i : Fin 4) (x : Point 2) (u : Axis) (y : Point 2) (v : Axis)
    (j : Fin 6) :
    tests T (plane (if 0 = i then -x else x)) (if 1 = i then -u else u)
      (plane (if 2 = i then -y else y)) (if 3 = i then -v else v) j =
        if rules j i then -tests T (plane x) u (plane y) v j
        else tests T (plane x) u (plane y) v j := by
  fin_cases i <;> fin_cases j <;>
    simp [tests,rules,plane_neg,neg_normal,normal_neg,neg_x,neg_y,pf_neg]

theorem system_sign (i : Fin 4) (w : Many.Inputs sizes) (j : Fin 6) :
    system T (Many.flip i w) j = if rules j i then -system T w j else system T w j :=
  raw_sign T i (w 0) (w 1) (w 2) (w 3) j

set_option maxHeartbeats 1500000 in
private theorem scaled {x u y v : Axis} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : tests T (a • x) (b • u) (c • y) (d • v) = 0) : tests T x u y v = 0 := by
  funext i
  have he := congrFun h i
  fin_cases i <;> simp [tests,normal_smul,smul_dotProduct,dotProduct_smul,block_x,block_y,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,pf_smul,
    ha.ne',hb.ne',hc.ne',hd.ne'] at he ⊢ <;> exact he

theorem selection (hz : Many.ZeroProperty 4) :
    ∃ x u y v : Axis, Axes x u ∧ Axes y v ∧ tests T x u y v = 0 := by
  obtain ⟨w,hw,hf⟩ := hz (n := sizes) (by decide) rules (by decide +kernel) coefficient
    (system T) (system_cont T) (system_sign T)
  obtain ⟨a,x,ha,hx,he⟩ := unit_scale (plane (w 0)) (plane_ne (hw 0))
  obtain ⟨b,u,hb,hu,he'⟩ := unit_scale (w 1 : Axis) (hw 1)
  obtain ⟨c,y,hc,hy,hg⟩ := unit_scale (plane (w 2)) (plane_ne (hw 2))
  obtain ⟨d,v,hd,hv,hg'⟩ := unit_scale (w 3 : Axis) (hw 3)
  rw [system,he,he',hg,hg'] at hf
  have ht := scaled T ha hb hc hd hf
  exact ⟨x,u,y,v,⟨hx,hu,congrFun ht 0⟩,⟨hy,hv,congrFun ht 1⟩,ht⟩

end TensorFrontiers.TR19.FourPfaffian
