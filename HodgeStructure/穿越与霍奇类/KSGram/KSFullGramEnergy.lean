import KSFullGramNormal

namespace KSGram
open KSFull KSClifford KSEnergy Finset
open scoped Matrix
noncomputable section

def weightedEnergy (G : M ℝ) (u v : V6) :=
  ∑ i : Positions, (weights i : ℝ) * energy G (pieces u v i)

theorem Ortho.liveEnergy {u v : V6} (o : Ortho u v)
    {x y n : VR} (p : tail6 x ∈ pairSpace u v) (q : tail6 y ∈ pairSpace u v)
    (r : tail6 n ∈ pairSpace u v) (t : (fibre ℝ).frame x y n) :
    (∀ i, primitive ((fibre ℝ).rotation x y) ((fibre ℝ).invPlane n) (pieces u v i)) ∧
    weightedEnergy ((fibre ℝ).metric x y n) u v = 4096000 := by
  have f := fun i => sharedPrimitive (o.commonPieces i) p q r t
  refine ⟨f,?_⟩
  have a (i : Positions) : chargeMap ((fibre ℝ).invPlane n) (sq4 (pieces u v i)) =
      -2 * energy ((fibre ℝ).metric x y n) (pieces u v i) := by
    have j := ((fibre ℝ).matched t).decomposition _ (o.commonPieces i).1
    rw [(f i).1,(f i).2,sub_self,energyZero] at j
    change charge (sq4 (pieces u v i)) ((fibre ℝ).invPlane n) = _
    linarith
  have e : chargeMap ((fibre ℝ).invPlane n) (zL ℝ) = -8192000 := chargeExact n t.2.1
  rw [←o.decomposition,map_sum] at e
  have h : -2 * weightedEnergy ((fibre ℝ).metric x y n) u v = -8192000 := by
    rw [←e,weightedEnergy,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,a,mul_left_comm]
  linarith

def diagonal : V6 := ![0,0,0,1,1,-1]
def line : V6 := (Real.sqrt 3)⁻¹ • diagonal
def ray0 : V6 := ![1,0,0,0,0,0]
def ray1 : V6 := ![0,1,0,0,0,0]
def ray2 : V6 := ![0,0,1,0,0,0]

theorem chosen : Quartet line ray0 ray1 ray2 := by
  have k : ((Real.sqrt 3)⁻¹:ℝ) * (Real.sqrt 3)⁻¹ = (3:ℝ)⁻¹ := by
    rw [←mul_inv,←pow_two,Real.sq_sqrt (by norm_num)]
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals norm_num [vdot,Fin.sum_univ_succ,ray0,ray1,ray2,line,diagonal,k]

theorem lineTilt (t : ℝ) : tail6 (axisNormal t) ∈ pairSpace line ray0 := by
  have p : 0 < Real.sqrt 3 := by positivity
  have v : tail6 (axisNormal t) = (beta t * Real.sqrt 3) • line := by
    rw [line,smul_smul,mul_inv_cancel_right₀ p.ne']
    funext i
    fin_cases i <;> simp [tail6,axisNormal,diagonal]
  rw [v]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem tiltEnergy (t : ℝ) (p : 0 < 1-3*t^2) :
    (fibre ℝ).plane (axisNormal t) = alpha t • inputForm (epsilon t) ∧
    (∀ i, primitive A ((fibre ℝ).invPlane (axisNormal t)) (pieces line ray0 i)) ∧
    weightedEnergy ((fibre ℝ).metric cp cq (axisNormal t)) line ray0 = 4096000 := by
  refine ⟨axisForm _,?_⟩
  rw [←standardAxis]
  exact chosen.toTriple.toOrtho.liveEnergy (x:=cp) (y:=cq)
    (by rw [zeros.1]; exact Submodule.zero_mem _) (by rw [zeros.2.1]; exact Submodule.zero_mem _)
    (lineTilt t) ⟨centerFrame.1,axisFrame t p⟩

end
end KSGram
