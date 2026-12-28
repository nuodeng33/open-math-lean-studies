module

public import ARealIndex.SphereCircleCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open Set
noncomputable section

def dotAngle (θ : ℝ) (v : ℝ × ℝ) := Real.cos θ*v.1+Real.sin θ*v.2
def crossAngle (θ : ℝ) (v : ℝ × ℝ) := Real.cos θ*v.2-Real.sin θ*v.1

def arcPatch (θ ε : ℝ) : Set (ℝ × ℝ) :=
  {v | 0<dotAngle θ v ∧ |crossAngle θ v|<Real.sin ε}

theorem arc_open (θ ε : ℝ) : IsOpen (arcPatch θ ε) := by
  change IsOpen ({v : ℝ × ℝ | 0<dotAngle θ v} ∩ {v : ℝ × ℝ | |crossAngle θ v|<Real.sin ε})
  have hD : Continuous (dotAngle θ) := by unfold dotAngle; fun_prop
  have hC : Continuous (crossAngle θ) := by unfold crossAngle; fun_prop
  exact (isOpen_lt continuous_const hD).inter (isOpen_lt hC.abs continuous_const)

theorem circlePoint_mem (θ : ℝ) : circlePoint θ∈unitCircle := by
  unfold unitCircle circlePoint
  change Real.cos θ^2+Real.sin θ^2=1
  linarith [Real.sin_sq_add_cos_sq θ]

theorem arc_center (θ ε : ℝ) (hε : 0<ε) (h : ε<Real.pi/2) :
    circlePoint θ∈arcPatch θ ε := by
  change 0<dotAngle θ (circlePoint θ) ∧ |crossAngle θ (circlePoint θ)|<Real.sin ε
  have h1 : dotAngle θ (circlePoint θ)=1 := by
    unfold dotAngle circlePoint
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : crossAngle θ (circlePoint θ)=0 := by unfold crossAngle circlePoint; ring
  rw [h1,h2,abs_zero]
  exact ⟨by norm_num,Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])⟩

theorem dot_angle_point (a θ : ℝ) : dotAngle θ (circlePoint a)=Real.cos (a-θ) := by
  unfold dotAngle circlePoint
  rw [Real.cos_sub]
  ring

theorem cross_angle_point (a θ : ℝ) : crossAngle θ (circlePoint a)=Real.sin (a-θ) := by
  unfold crossAngle circlePoint
  rw [Real.sin_sub]
  ring

theorem point_in_arc (a θ ε : ℝ) (hε : 0<ε) (hε' : ε<Real.pi/2)
    (ha : a∈Ioo (θ-ε) (θ+ε)) : circlePoint a∈arcPatch θ ε := by
  change 0<dotAngle θ (circlePoint a) ∧ |crossAngle θ (circlePoint a)|<Real.sin ε
  rw [dot_angle_point,cross_angle_point]
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1],by linarith [ha.2]⟩
  · rw [abs_lt]
    have H := Real.strictMonoOn_sin
    have h1 := H (a:= -ε) (b:=a-θ)
      ⟨by linarith,by linarith [Real.pi_pos]⟩ ⟨by linarith [ha.1],by linarith [ha.2]⟩ (by linarith [ha.1])
    have h2 := H (a:=a-θ) (b:=ε)
      ⟨by linarith [ha.1],by linarith [ha.2]⟩ ⟨by linarith [Real.pi_pos],by linarith⟩ (by linarith [ha.2])
    rw [Real.sin_neg] at h1
    exact ⟨h1,h2⟩

theorem arc_angle (θ ε : ℝ) (hε : 0<ε) (hε' : ε<Real.pi/2)
    (v : ℝ × ℝ) (hv : v∈unitCircle) (hO : v∈arcPatch θ ε) :
    ∃ a∈Ioo (θ-ε) (θ+ε), circlePoint a=v := by
  let x := dotAngle θ v
  let y := crossAngle θ v
  have hn : v.1^2+v.2^2=1 := hv
  have hxy : x^2+y^2=1 := by
    unfold x y dotAngle crossAngle
    linear_combination (v.1^2+v.2^2)*Real.sin_sq_add_cos_sq θ+hn
  have hx : 0<x := hO.1
  have hy : |y|<Real.sin ε := hO.2
  have hy1 : y∈Icc (-1:ℝ) 1 := by
    exact ⟨by linarith [(abs_lt.mp hy).1,Real.sin_le_one ε],by linarith [(abs_lt.mp hy).2,Real.sin_le_one ε]⟩
  let a := θ+Real.arcsin y
  have hδ : Real.arcsin y∈Ioo (-ε) ε := by
    constructor
    · have hh := (Real.lt_arcsin_iff_sin_lt (x:= -ε) (y:=y)
        ⟨by linarith,by linarith [Real.pi_pos]⟩ hy1).2
      apply hh
      rw [Real.sin_neg]
      exact (abs_lt.mp hy).1
    · exact (Real.arcsin_lt_iff_lt_sin hy1 ⟨by linarith [Real.pi_pos],hε'.le⟩).2 (abs_lt.mp hy).2
  have hs : Real.sin (Real.arcsin y)=y := Real.sin_arcsin' hy1
  have hc : Real.cos (Real.arcsin y)=x := by
    rw [Real.cos_arcsin,show 1-y^2=x^2 by linarith [hxy],Real.sqrt_sq hx.le]
  refine ⟨a,⟨by dsimp [a]; linarith [hδ.1],by dsimp [a]; linarith [hδ.2]⟩,?_⟩
  unfold circlePoint a
  rw [Real.cos_add,Real.sin_add,hc,hs]
  apply Prod.ext <;> dsimp only
  · unfold x y dotAngle crossAngle
    linear_combination v.1*Real.sin_sq_add_cos_sq θ
  · unfold x y dotAngle crossAngle
    linear_combination v.2*Real.sin_sq_add_cos_sq θ

theorem arc_angle_inj (θ ε : ℝ) (_hε : 0<ε) (hε' : ε<Real.pi/2) :
    InjOn circlePoint (Ioo (θ-ε) (θ+ε)) := by
  intro a ha b hb hab
  have hh := congrArg (crossAngle θ) hab
  rw [cross_angle_point,cross_angle_point] at hh
  have he : a-θ=b-θ :=
    Real.strictMonoOn_sin.injOn ⟨by linarith [ha.1],by linarith [ha.2]⟩
      ⟨by linarith [hb.1],by linarith [hb.2]⟩ hh
  linarith

end
end MultiplicationBudget.ARealIndex.Sphere
