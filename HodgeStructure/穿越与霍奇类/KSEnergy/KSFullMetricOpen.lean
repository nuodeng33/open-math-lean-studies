import KSFullPositive

namespace KSClifford.System
open KSClifford KSEnergy Filter Topology
open scoped Matrix
noncomputable section

variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (A : System ℝ I N)
variable {X : Type*} [TopologicalSpace X] {s : X} {x y a : X → I → ℝ}

theorem continuousVec : Continuous (fun u : I → ℝ => A.vec u) := by
  unfold vec
  fun_prop

theorem metricContinuous : Continuous (fun p : (I → ℝ) × (I → ℝ) × (I → ℝ) =>
      A.metric p.1 p.2.1 p.2.2) := by
  have h := A.continuousVec
  unfold metric invPlane rotation
  fun_prop

theorem metricAt (hx : ContinuousAt x s) (hy : ContinuousAt y s)
    (ha : ContinuousAt a s) : ContinuousAt (fun t => A.metric (x t) (y t) (a t)) s :=
  by
    let f : X → (I → ℝ) × (I → ℝ) × (I → ℝ) := fun t => (x t,y t,a t)
    have hf : ContinuousAt f s := hx.prodMk (hy.prodMk ha)
    exact (A.metricContinuous.continuousAt (x:=f s)).comp (f:=f) hf

theorem unitAt (hx : ContinuousAt x s) (h : 0 < A.dot (x s) (x s)) :
    ContinuousAt (fun t => A.unit (x t)) s := by
  have d := A.continuousDot hx hx
  have r : ContinuousAt (fun t => A.length (x t)) s := d.sqrt
  exact (r.inv₀ (A.lengthPos h).ne').smul hx

def valid (x y a : I → ℝ) := faithful (A.metric x y a) ∧ metricPositive (A.metric x y a)

theorem nearby (hx : ContinuousAt x s) (hy : ContinuousAt y s)
    (ha : ContinuousAt a s) (h : A.valid (x s) (y s) (a s)) :
    ∀ᶠ t in 𝓝 s, A.valid (x t) (y t) (a t) := by
  have c := A.metricAt hx hy ha
  exact (c.eventually (faithfulOpen.mem_nhds h.1)).and
    (c.eventually (metricOpen.mem_nhds h.2))

theorem rotateThree {p q r : I → ℝ} (h : A.frame p q r) :
    A.frame q r p ∧ A.metric q r p = A.metric p q r := by
  have e : A.frame q r p :=
    ⟨⟨h.1.2.1,h.2.1,h.2.2.2⟩,h.1.1,(A.dot_swap _ _).trans h.1.2.2,
      (A.dot_swap _ _).trans h.2.2.1⟩
  refine ⟨e,?_⟩
  classical
  apply A.metricEq h e
  refine ⟨!![0,1,0; 0,0,1; 1,0,0],?_,?_⟩
  · norm_num [Matrix.det_fin_three]
  ext i j
  fin_cases i <;> simp [bundleRows,Matrix.mul_apply,Fin.sum_univ_three]

theorem definite [DecidableEq I] {p q r : I → ℝ} (h : A.frame p q r)
    (v : A.valid p q r) : (A.metric p q r).PosDef :=
  metricPosDef v.2 (A.matched h).symm

end
end KSClifford.System

namespace KSFull
open KSClifford KSEnergy Filter Topology
noncomputable section

theorem anchorContinuous : ContinuousAt axisNormal 0 := by
  have r : (1:ℝ)-3*0^2 ≠ 0 := by norm_num
  apply continuousAt_pi.mpr
  intro i
  have ha : ContinuousAt alpha 0 := by unfold alpha; fun_prop (disch := exact r)
  have hb : ContinuousAt beta 0 := by unfold beta; fun_prop (disch := exact r)
  fin_cases i
  · exact ha
  · exact continuousAt_const (y:=0)
  · exact continuousAt_const (y:=0)
  · exact continuousAt_const (y:=0)
  · exact continuousAt_const (y:=0)
  · exact continuousAt_const (y:=0)
  · exact hb
  · exact hb
  · exact hb.neg

theorem normalZero : axisNormal 0 = ch := by
  funext i
  fin_cases i <;> norm_num [axisNormal,ch,alpha,beta]

theorem goodZero : (fibre ℝ).valid cp cq (axisNormal 0) := by
  rw [normalZero,KSClifford.System.valid,centerMetric]
  exact ⟨faithfulOne,metricOne⟩

theorem goodSmall : ∀ᶠ t in 𝓝 (0:ℝ), (fibre ℝ).valid cp cq (axisNormal t) :=
  (fibre ℝ).nearby continuousAt_const continuousAt_const anchorContinuous goodZero

theorem goodParameter (δ : ℝ) (hδ : 0 < δ) :
    ∃ t, 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ ∧
      (fibre ℝ).frame cp cq (axisNormal t) ∧ (fibre ℝ).valid cp cq (axisNormal t) := by
  obtain ⟨r,u,w⟩ := Metric.eventually_nhds_iff.mp goodSmall
  obtain ⟨t,h,a,e,k⟩ := anchorFor (min δ r) (lt_min hδ u)
  have t0 : 0 < t := by
    have m : 0 < 1+3*t^2 := by positivity
    rw [epsilon,lt_div_iff₀ m] at e
    linarith
  have b : t ≤ epsilon t := by
    have m : 0 < 1+3*t^2 := by positivity
    rw [epsilon,le_div_iff₀ m]
    nlinarith [mul_pos t0 h]
  have d : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos t0]
    exact b.trans_lt (lt_min_iff.mp k).2
  exact ⟨t,a,e,(lt_min_iff.mp k).1,⟨centerFrame.1,axisFrame t h⟩,w d⟩

end
end KSFull
