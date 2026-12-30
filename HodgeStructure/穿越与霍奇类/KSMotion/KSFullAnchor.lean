import KSFullReach
import KSFullTurns

namespace KSFull
open KSClifford KSClifford.System Filter Topology
noncomputable section

def alpha (t : ℝ) := (1+3*t^2)/(1-3*t^2)
def beta (t : ℝ) := 2*t/(1-3*t^2)
def epsilon (t : ℝ) := 2*t/(1+3*t^2)

def axisNormal (t : ℝ) : VR :=
   ![alpha t,0,0,0,0,0,beta t,beta t,-beta t]

theorem alphaEpsilon (t : ℝ) : alpha t * epsilon t = beta t := by
  have k : 1+3*t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  rw [alpha,epsilon,beta,div_mul_div_comm,mul_comm (1+3*t^2),mul_div_mul_right _ _ k]

theorem axisFrame (t : ℝ) (ht : 0 < 1-3*t^2) :
    (fibre ℝ).dot (axisNormal t) (axisNormal t) = 1 ∧
    (fibre ℝ).dot cp (axisNormal t) = 0 ∧
    (fibre ℝ).dot cq (axisNormal t) = 0 := by
  simp [dotF,axisNormal,cp,cq,alpha,beta]
  have q := ht.ne'
  field_simp
  ring

def inputForm (e : ℝ) :=
   (fibre ℝ).P 0 + e • ((fibre ℝ).P 6 + (fibre ℝ).P 7 - (fibre ℝ).P 8)

theorem axisForm (t : ℝ) :
    (fibre ℝ).plane (axisNormal t) = alpha t • inputForm (epsilon t) := by
  rw [plane_apply,inputForm,smul_add,smul_smul,alphaEpsilon]
  simp [axisNormal,Fin.sum_univ_succ,smul_add,smul_sub]
  abel

theorem anchorFor (δ : ℝ) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < 1-3*t^2 ∧ 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ := by
  let t := min (δ/4) (1/4)
  have h : 0 < t := lt_min (by linarith) (by norm_num)
  have b : t ≤ 1/4 := min_le_right _ _
  have c : t ≤ δ/4 := min_le_left _ _
  have a : 0 < 1-3*t^2 := by nlinarith
  have d : 0 < 1+3*t^2 := by nlinarith
  refine ⟨t,a,div_pos d a,div_pos (by linarith) d,?_⟩
  rw [epsilon,div_lt_iff₀ d]
  nlinarith [mul_nonneg hd.le (sq_nonneg t)]

theorem centerRotation :
    (fibre ℝ).rotation cp cq = base ℝ (rational (signedMat NineTable.complexUnit)) := by
  have h (i : Axis) : (fibre ℝ).E i = base ℝ (eqAxis i) := rfl
  simp [rotation,vec,cp,cq,Fin.sum_univ_succ,h,←map_mul,qCenter]

theorem localToMarked (d : ℚ) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ ∧
      (fibre ℝ).plane (axisNormal t) = alpha t • inputForm (epsilon t) ∧
      ∀ V ∈ 𝓝 (cp,cq,cq,axisNormal t,cp), ∃ w : FourWord, ∃ u v : VR, ∃ n : VQ,
        (fibre ℝ).rays (axisNormal t) cq u v ∈ V ∧
        (fibre ℝ).turns (axisNormal t) cq u v ∧ polarizedAt d n u v ∧
        actual.regular w ∧ IsUnit (actual.operator w) ∧
        actual.multiplier w ≠ 0 ∧
        base ℝ (actual.operator w) * periodV ℝ d x y =
          (fibre ℝ).rotation u v * base ℝ (actual.operator w) ∧
        scales (actual.operator w) (actual.multiplier w ^ 2) targetQ := by
  obtain ⟨t,ht,ha,h0,h1⟩ := anchorFor δ hδ
  refine ⟨t,ha,h0,h1,axisForm _,?_⟩
  intro V hV
  obtain ⟨s,p,q⟩ := axisFrame t ht
  obtain ⟨U,hU,k⟩ := (fibre ℝ).openTurns _ _ _ centerFrame.1 s p q _ hV
  obtain ⟨w,u,v,n,l,m,r⟩ := rationalTransport d x y hx hy h U hU
  obtain ⟨b,c⟩ := k u v l m.1
  exact ⟨w,u,v,n,b,c,m,r⟩

end
end KSFull
