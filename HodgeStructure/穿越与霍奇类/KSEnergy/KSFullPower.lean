import KSFullMarked

namespace KSFull.Gauge
open KSClifford KSClifford.System KSEnergy KSElliptic MeasureTheory Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {s : ℝ} {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Gauge μ L s Cnn A E V)

def startingData (e : ℝ) (c : Cnn) :=
   let J := base ℝ (rational (signedMat NineTable.complexUnit))
   G.bar c J * G.bar c J = 0 ∧ ∃ B, inputForm e * B = 1 ∧ G.residual c B = 0

theorem startingSolution {t : ℝ} {c : Cnn} (ha : 0 < alpha t)
    (f : (fibre ℝ).frame cp cq (axisNormal t)) (h : G.startingData (epsilon t) c) :
    G.YM c cp cq (axisNormal t) := by
  rw [G.splitYM,←G.squareZero _ _ ((fibre ℝ).matched f).complex,centerRotation]
  obtain ⟨k,B,hB,e⟩ := h
  refine ⟨k,?_⟩
  have z := ((fibre ℝ).inversePlane _ f.2.1).2
  rw [axisForm,mul_smul_comm] at z
  have q := congrArg (fun U : M ℝ => U * B) z
  rw [smul_mul_assoc,Matrix.mul_assoc,hB,mul_one,one_mul] at q
  rw [G.contraction,←q] at e
  rw [G.contraction]
  intro x i
  have a := e x i
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left ha.ne'

variable [μ.IsOpenPosMeasure] [CompleteSpace E] [CompleteSpace V]

theorem marked {t : ℝ} {c : Cnn} (ha : 0 < alpha t)
    (f : (fibre ℝ).frame cp cq (axisNormal t)) (v : (fibre ℝ).valid cp cq (axisNormal t))
    (init : G.startingData (epsilon t) c) (P : G.Analysis c cp cq (axisNormal t))
    {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    ∃ w u v n b c', polarLink d x y w u v n ∧ G.endpoint u v b c' := by
  obtain ⟨U,hU,r⟩ := G.openPeriod f v (G.startingSolution ha f init) P
  have z : ∃ U ∈ 𝓝 (cp,cq), ∀ u v, (u,v) ∈ U → (fibre ℝ).orthonormal u v →
      ∃ b, (fibre ℝ).frame u v b ∧ (fibre ℝ).valid u v b ∧ ∃ c', G.endpoint u v b c' := by
    refine ⟨U,hU,?_⟩
    intro u v e k
    obtain ⟨b,c',hc⟩ := r u v e k
    exact ⟨b,hc.1,hc.2.1,c',hc⟩
  obtain ⟨w,u,v,n,b,l,_,_,c',q⟩ := transfer hd x y hx hy h _ z
  exact ⟨w,u,v,n,b,c',l,q⟩

/-- A single admissible small tilt and its linear data suffice for
every degree and every period. No neighborhood of solutions occurs
as an assumption. -/
theorem universal (δ : ℝ) (hδ : 0 < δ) :
    ∃ t, 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ ∧
      (fibre ℝ).frame cp cq (axisNormal t) ∧ (fibre ℝ).valid cp cq (axisNormal t) ∧
      ∀ c : Cnn, G.startingData (epsilon t) c → G.Analysis c cp cq (axisNormal t) →
       ∀ d : ℚ, 0 < d → ∀ x y : Fin 8 → ℝ,
       vDot ℝ d x x = 1 → vDot ℝ d y y = 1 → vDot ℝ d x y = 0 →
        ∃ w u v n b c', polarLink d x y w u v n ∧ G.endpoint u v b c' := by
  obtain ⟨t,r,i,j,f,v⟩ := goodParameter δ hδ
  exact ⟨t,r,i,j,f,v,fun _ h P _ hd => G.marked r f v h P hd⟩

end
end KSFull.Gauge
