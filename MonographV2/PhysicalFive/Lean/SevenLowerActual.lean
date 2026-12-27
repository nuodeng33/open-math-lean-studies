import OrdinaryRootDecode
import StructureCompetition.IsolatedGaps.Dilation
import StructureCompetition.Marks45.NilShape

/-! The common frame, the analytic contact and the three isolated marks at
the original central shape. Both the constant and positive upper entries
use the same scaling and the same lower roots. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open BoxCheck.Four Marks45 IsolatedGaps Set Filter Topology
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1050000

def listed (y v : ℝ) : Prop := v = 0 ∨ finiteTest y v⁻¹ = 0

theorem finite_listed (z : Roots) (r : AtRoot z) (i : Fin 3) : listed z.x0 (finitePos z i) :=
  Or.inr (finite_test z r i)

def cubeScale (y : ℝ) : ℝ := root3 (solalpha y)
def secondScale (y : ℝ) : ℝ := sollambda y / cubeScale y

theorem scale_properties {y : ℝ} (h : y ∈ Ioo lo hi) :
    0 < cubeScale y ∧ cubeScale y ^ 3 = solalpha y ∧ cubeScale y * secondScale y = sollambda y := by
  have he : cubeScale y ^ 3 = solalpha y := cube_root3 _
  have hp : 0 < cubeScale y := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    rw [he,zero_pow (by decide : 3 ≠ 0)]
    exact (upper_solution_guards h).1
  exact ⟨hp,he,mul_div_cancel₀ _ hp.ne'⟩

def physicalFrame (k n e : ℝ) : Eleven :=
  ![k,-k/3,(-671/516)*k,n,-n/3,(-671/516)*n+(-783751277/183184128)*k^2,
    1+7*(k*n)/3,e,-1,-5,3]

def frame (y : ℝ) := physicalFrame (cubeScale y) (secondScale y) (solell y)

theorem pivot_frame (k n e : ℝ) :
    pivot (physicalFrame k n e) = 1 + (77/9)*(k*n) := by
  norm_num [pivot,physicalFrame,shiftU,shiftSq]
  ring

theorem pivot_positive {y : ℝ} (hy : y ∈ Ioo lo hi) : 0 < pivot (frame y) := by
  rw [frame,pivot_frame,(scale_properties hy).2.2]
  exact (upper_solution_guards hy).2.2.2

def lineY (y v : ℝ) := y-tangentSlope y*v
def lineX (y v : ℝ) := -1-lineY y v
def lineZ (y v : ℝ) := upperArm v (lineY y v)

theorem lower_rows {y v : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (hv : listed y v) :
    reciprocalRows v (lineY y v) (lineZ y v) = (0,0) := by
  have hex : ∃ z, reciprocalRows v (lineY y v) z = (0,0) := by
    by_cases h : v = 0
    · subst v
      refine ⟨zeroArm y,?_⟩
      simpa [lineY] using (reciprocal_contact y (zeroArm y)).mpr ⟨hp,rfl⟩
    refine ⟨((y-q0 y v⁻¹/q1 y v⁻¹)-lineY y v)/v,
      (reciprocal_all hy hp v _).mpr (Or.inr ⟨h,Or.resolve_left hv h,?_⟩)⟩
    rw [mul_div_cancel₀ _ h]
    exact add_sub_cancel _ _
  obtain ⟨z,hz⟩ := hex
  have he : z = lineZ y v :=
    upperArm_unique (upperDen_guard hy hv) (congrArg Prod.snd hz)
  rw [← he]
  exact hz

def high (y v X Z : ℝ) : Fin 4 → ℝ :=
  upperPositive (solalpha y) (sollambda y) (solell y) v X Z

def intercept (y : ℝ) : Fin 4 → ℝ := high y 0 (-1-y) 0
def slope (y : ℝ) : Fin 4 → ℝ := high y 1 (-1-y+tangentSlope y) 0 - intercept y

theorem mark_interpolation {y v : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : listed y v) :
    upperConstant (solalpha y) (sollambda y) (solell y) v (lineY y v) (lineZ y v) =
      solH0 y + v*solH1 y ∧
    high y v (lineX y v) (lineZ y v) = intercept y + v • slope y := by
  refine ⟨upper_marked_values hy hp hv (lower_rows hy hp hv),?_⟩
  rw [show lineX y v = -1-y+tangentSlope y*v by unfold lineX lineY; ring]
  funext i
  exact upper_common_line _ _ _ _ _ _ _ i

theorem contact_jet {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    ∃ Y Z : ℝ → ℝ, Y 0 = y ∧ Z 0 = zeroArm y ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
      (∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v) = (0,0)) ∧
      HasDerivAt (fun v => -1-Y v) (tangentSlope y) 0 ∧
      HasDerivAt (fun v => upperConstant (solalpha y) (sollambda y) (solell y) v
        (Y v) (Z v)) (solH1 y) 0 ∧
      ∀ i : Fin 4, HasDerivAt (fun v => high y v (-1-Y v) (Z v) i) (slope y i) 0 := by
  obtain ⟨Y,Z,hY,hZ,aY,aZ,dY,hg,_⟩ := true_lower_germ hp
  have dX : HasDerivAt (fun v => -1-Y v) (tangentSlope y) 0 := by
    have hd := (hasDerivAt_const (0:ℝ) (-1:ℝ)).sub dY
    rw [zero_sub,neg_neg] at hd
    exact hd
  exact ⟨Y,Z,hY,hZ,aY,aZ,hg,dX,(all_constant_jets hy hp hY dY hg).2,
    fun i => upper_true_jet (A:=-1-y) (Z:=Z) dX _ _ _ i⟩

#print axioms scale_properties
#print axioms pivot_positive
#print axioms lower_rows
#print axioms mark_interpolation
#print axioms contact_jet
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
