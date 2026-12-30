import KSFullPullPolar

namespace KSFull
open KSClifford KSClifford.System KSEnergy Filter Topology
open scoped Matrix
noncomputable section

def polarLink (d : ℚ) (x y : Fin 8 → ℝ) (w : FourWord) (u v : VR) (n : VQ) :=
  polarizedAt d n u v ∧ actual.regular w ∧ IsUnit (actual.operator w) ∧
  actual.multiplier w ≠ 0 ∧
  base ℝ (actual.operator w) * periodV ℝ d x y =
     (fibre ℝ).rotation u v * base ℝ (actual.operator w) ∧
  scales (actual.operator w) (actual.multiplier w ^ 2) targetQ ∧
  ∃ P Q : QMat, Polar (periodV ℝ d x y) (base ℝ P) ∧
     Polar ((fibre ℝ).rotation u v) (base ℝ Q) ∧
     (Q = actual.plane n ∨ Q = -actual.plane n) ∧
     actual.operator w * P * (actual.operator w)ᵀ = Q

/-- At any period of V_d, a rational, polarized comparison with
a solution in the chosen open set. S is any auxiliary structure. -/
theorem transfer {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    (S : VR → VR → VR → Prop)
    (openSet : ∃ U ∈ 𝓝 (cp,cq), ∀ u v, (u,v) ∈ U → (fibre ℝ).orthonormal u v →
      ∃ b, (fibre ℝ).frame u v b ∧ (fibre ℝ).valid u v b ∧ S u v b) :
    ∃ w u v n b, polarLink d x y w u v n ∧
       (fibre ℝ).frame u v b ∧ (fibre ℝ).valid u v b ∧ S u v b := by
  obtain ⟨U,hU,f⟩ := openSet
  obtain ⟨w,u,v,n,l,m,r,i,t,e,q⟩ := rationalTransport d x y hx hy h U hU
  obtain ⟨b,hb,g,z⟩ := f u v l m.1
  obtain ⟨Q,k,hq⟩ := reachedPositive hd m hb g
  obtain ⟨P,hp,c⟩ := pulledPositive i e hq
  exact ⟨w,u,v,n,b,⟨m,r,i,t,e,q,P,Q,hp,hq,k,c⟩,hb,g,z⟩

theorem polarNeighborhood :
    ∃ U ∈ 𝓝 (cp,cq), ∀ u v, (u,v) ∈ U → (fibre ℝ).orthonormal u v →
      ∃ b, (fibre ℝ).frame u v b ∧ (fibre ℝ).valid u v b ∧ True := by
  let r : VR × VR → VR := fun t => (fibre ℝ).normalRay t.1 t.2 ch
  obtain ⟨p,h,a,b⟩ := centerFrame
  have k := ((fibre ℝ).ray_center _ _ _ a b).1
  have r0 : r (cp,cq) = ch := k
  have rc : ContinuousAt r (cp,cq) :=
    ((fibre ℝ).rayContinuous continuous_fst.continuousAt
      continuous_snd.continuousAt (continuousAt_const (y:=ch))).1
  have w : 0 < (fibre ℝ).dot (r (cp,cq)) (r (cp,cq)) := by rw [r0,h]; norm_num
  have c := (fibre ℝ).unitAt rc w
  have z : (fibre ℝ).valid cp cq ((fibre ℝ).unit (r (cp,cq))) := by
    rw [r0,(fibre ℝ).unitFixed h,valid,centerMetric]
    exact ⟨faithfulOne,metricOne⟩
  have t := (fibre ℝ).nearby (s:=(cp,cq)) (x:=Prod.fst) (y:=Prod.snd)
    continuous_fst.continuousAt continuous_snd.continuousAt c z
  have g := ((fibre ℝ).continuousDot rc rc).eventually (lt_mem_nhds w)
  refine ⟨_,t.and g,?_⟩
  intro u v l f
  obtain ⟨l₁,l₂⟩ := l
  obtain ⟨a₁,a₂,_⟩ := (fibre ℝ).normalData u v ch f h
  refine ⟨_,⟨f,(fibre ℝ).unitNorm l₂,?_,?_⟩,l₁,trivial⟩
  · rw [unit,dot_m,a₁,mul_zero]
  rw [unit,dot_m,a₂,mul_zero]

theorem allPolar {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    (periodV ℝ d x y) * (periodV ℝ d x y) = -1 ∧
    ∃ P : QMat, Polar (periodV ℝ d x y) (base ℝ P) := by
  have e := (starting d x y hx hy h).1
  obtain ⟨w,u,v,n,b,r,_⟩ := transfer hd x y hx hy h (fun _ _ _ => True) polarNeighborhood
  obtain ⟨P,_,t,_⟩ := r.2.2.2.2.2.2
  exact ⟨(fibre ℝ).complex _ _ e.1 e.2.1 e.2.2,P,t⟩

end
end KSFull
