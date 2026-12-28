import Chapter10SelectCluster
import SevenActualRead

/-! Physical charts with an independently selected vector of finite errors. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual
open Radial (arm degreeAt target)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


structure Config where
  p : Selection.Datum
  good : Selection.Good p.param
  k : ℝ
  n : ℝ
  cube : k^3 = p.a
  prod : k*n = p.l

open IsolatedGaps in
def config (p : Selection.Datum) (h : Selection.Good p.param) : Config :=
  let k := root3 p.a
  have hk : k^3 = p.a := cube_root3 _
  have hn : k ≠ 0 := by
    intro hz
    have pos : 0 < p.a := h.1
    rw [hz, zero_pow (by decide : 3 ≠ 0)] at hk
    exact pos.ne hk
  ⟨p,h,k,p.l/k,hk,mul_div_cancel₀ _ hn⟩

variable (u : Config)

def frame := physicalFrame u.k u.n u.p.e

theorem positive : 0 < pivot (frame u) := by
  rw [frame,pivot_frame,u.prod]
  exact u.good.2.2.2

def mark (y v : ℝ) : Thirteen :=
  armCore (u.k) (u.n) v (lineY y v) (lineZ y v)

def markSlope (y v V : ℝ) : Thirteen :=
  if v = V then deriv (mark u y) v else (V-v)⁻¹ • (mark u y V-mark u y v)

def chart (y v V : ℝ) : Marks45.Chart :=
  markedChart y (v,V) (frame u) (mark u y v - v • markSlope u y v V) (markSlope u y v V)

theorem all_guards {y : ℝ} (h : y ∈ Ioo lo hi) (v V : ℝ) :
    (∀ t, armGuard (chart u y v V) t) ∧ pivot (chart u y v V).1 ≠ 0 ∧
    (Strict (chart u y v V) ↔ v ≠ V) := by
  have hg (t) : armGuard (chart u y v V) t := markChart_guard h _ _ _ _ t
  have hp : pivot (chart u y v V).1 ≠ 0 := (positive u).ne'
  have hd : discriminant (chart u y v V) = (v-V)^2 := markChart_disc ..
  refine ⟨hg,hp,fun hs => ?_,fun hd' => ⟨?_,fun t _ => hg t,hp⟩⟩
  · simpa [hd,sq_pos_iff,sub_eq_zero] using hs.distinct
  rw [hd]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hd')

theorem mark_x (y v : ℝ) : mark u y v 0 = -1-y+v*tangentSlope y := by
  change -1-(y-tangentSlope y*v) = _
  ring

theorem line_at (y v V t : ℝ) :
    interpolate (chart u y v V) t 0 = -1-y+t*tangentSlope y := by
  simp [interpolate,chart,markedChart]

theorem mark_left (y v V : ℝ) : interpolate (chart u y v V) v = mark u y v := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [line_at,mark_x]
  simp only [interpolate,chart,markedChart,Pi.add_apply,Pi.smul_apply,
    Function.update_of_ne h,Pi.sub_apply,sub_add_cancel]

theorem mark_right (y v V : ℝ) : interpolate (chart u y v V) V = mark u y V := by
  by_cases h : v = V
  · subst V
    exact mark_left ..
  have e : (mark u y v - v • markSlope u y v V) + V • markSlope u y v V = mark u y V := by
    rw [sub_add_eq_add_sub,add_sub_assoc,← sub_smul,markSlope,ite_eq_right h,
      smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm h)),add_sub_cancel]
  funext i
  by_cases hi : i = 0
  · subst i
    rw [line_at,mark_x]
  simpa only [interpolate,chart,markedChart,Pi.add_apply,Pi.smul_apply,
    Function.update_of_ne hi] using congrFun e i

theorem shape_values (y v V : ℝ) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    let z := chart u y v V
    pure4 z = -1 ∧ pure3 z = 1 ∧ pure2 z = 0 ∧ z.2.1 9 = -1 := by
  have hu (a : ℝ) :
      val4 a (mark u y a) = -1+a ∧ val3 a (mark u y a) = 1-2*a ∧
      val2 a (mark u y a) = 0 ∧ mark u y a 9 = -1+4*a := pure_at_mark ..
  rcases h with ne | ⟨rfl,rfl⟩
  · obtain ⟨a,b,c,d⟩ := hu v
    obtain ⟨e,f,g,j⟩ := hu V
    have hx := pure_quotient (chart u y v V) v V rfl rfl
    simp only [mark_left,mark_right,a,b,c,d,e,f,g,j] at hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
    have hm := sub_ne_zero.mpr ne.symm
    refine ⟨mul_left_cancel₀ hm ?_,mul_left_cancel₀ hm ?_,
      mul_left_cancel₀ hm ?_,mul_left_cancel₀ hm ?_⟩
    · rw [h₁]; ring
    · rw [h₂]; ring
    · rw [h₃]; ring
    rw [h₄]; ring
  let z := chart u y 0 0
  have hπ : z.2.2.2.2 = 0 := mul_zero _
  have hL : z.2.1 = mark u y 0 := by
    simpa only [interpolate,zero_smul,add_zero] using mark_left u y 0 0
  change pure4 z = -1 ∧ pure3 z = 1 ∧ pure2 z = 0 ∧ z.2.1 9 = -1
  obtain ⟨a,b,c,d⟩ := hu 0
  simp only [pure4,pure3,pure2,offset4,offset3,offset2,hπ,hL,zero_mul,mul_zero,sub_zero]
  simp only [val4,val3,val2,zero_mul,mul_zero,zero_div,add_zero,sub_zero] at a b c d
  exact ⟨a,by linarith only [b],by linarith only [c],d⟩

theorem physical_shape {y v V : ℝ} (_hy : y ∈ Ioo lo hi) (_hp : Phi y = 0)
    (_hv : listed y v) (_hV : listed y V) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    shape 0 (chart u y v V) = ![-1,1,0,-1] := by
  obtain ⟨a,b,c,d⟩ := shape_values u y v V h
  rw [nil_shape,nilValues,a,b,c,d]

private theorem local_diff (k n : ℝ) {Y Z : ℝ → ℝ}
    (hY : DifferentiableAt ℝ Y 0) (hZ : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun v : ℝ => armCore k n v (Y v) (Z v)) 0 := by
  have hd : 1 - 4*(0:ℝ)*(-1-Y 0) ≠ 0 := by norm_num
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [armCore,solveK,solveE]
    <;> fun_prop (disch := first | exact hd | norm_num)

theorem mark_diff (y : ℝ) : DifferentiableAt ℝ (mark u y) 0 :=
  local_diff _ _ (Y := lineY y) (Z := lineZ y) (by unfold lineY; fun_prop) (lineZ_diff y)

theorem mark_contact (y : ℝ) : mark u y 0 = (chart u y 0 0).2.1 := by
  simpa only [interpolate,zero_smul,add_zero] using (mark_left u y 0 0).symm

theorem mark_contact_derivative (y : ℝ) :
    HasDerivAt (mark u y) (chart u y 0 0).2.2.1 0 := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [chart,markedChart,mark_x,Function.update_self]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (tangentSlope y)).const_add (-1-y))
  simp only [chart,markedChart,Function.update_of_ne hi,markSlope,ite_true]
  exact (hasDerivAt_pi.mp (mark_diff u y).hasDerivAt) i

theorem arm_contact (y : ℝ) (n : ℕ) :
    HasDerivAt (fun v => Radial.arm (frame u) (mark u y v) v n)
      (Radial.hi (chart u y 0 0) n + frame u 8 * Radial.lo (chart u y 0 0) n) 0 :=
  Radial.arm_ray_derivative (chart u y 0 0)
    (by change (0:ℝ)+0=0; exact zero_add _) (by change (0:ℝ)*0=0; exact zero_mul _)
    (mark u y) (mark_contact_derivative u y) (mark_contact u y) n

#print axioms physical_shape
#print axioms arm_contact
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
