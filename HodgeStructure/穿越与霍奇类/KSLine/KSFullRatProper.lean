import KSFullRatReverse

namespace KSGram
open KSFull KSClifford KSTorus KSEnergy
open scoped Matrix
noncomputable section

variable {u v w : V6}

theorem positiveSlices {d : ℚ} (hd : 0 < d) {x y : Fin 8 → ℝ}
    (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    (o : Ortho u v) (a : QRay u) (b : QRay v)
    (i : tail6 (includeV ℝ d x) ∈ pairSpace u v)
    (j : tail6 (includeV ℝ d y) ∈ pairSpace u v) :
    MarkedClass (origin x y hx hy h) ∧ realized (origin x y hx hy h) (fun r => 0 < r) := by
  refine ⟨independent hd _ _ hx hy h,(realizedIff _ _).mpr ?_⟩
  exact bySquares.weaken (o.overIntegral a b) (fun _ e => e.atPoint (starting d _ _ hx hy h).1 i j)

theorem signedSlices {d : ℚ} (hd : 0 < d) {x y : Fin 8 → ℝ}
    (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    (o : Triple u v w) (a : QRay u) (b : QRay v) (c : QRay w)
    (f : includeV ℝ d x 0 = 0) (g : includeV ℝ d y 0 = 0)
    (i : tail6 (includeV ℝ d x) ∈ triSpace u v w)
    (j : tail6 (includeV ℝ d y) ∈ triSpace u v w) :
    MarkedClass (origin x y hx hy h) ∧ realized (origin x y hx hy h) (fun _ => True) := by
  refine ⟨independent hd _ _ hx hy h,(realizedIff _ _).mpr ?_⟩
  exact bySquares.weaken (o.fixedIntegral a b c) (fun _ e =>
    e.atPoint (starting d _ _ hx hy h).1 f g i j)

theorem fullAnchor :
    ∃ (I : Type) (_inst : Fintype I) (Z : I → KSFull.Mat) (g : I → ℚ),
      (∀ i, 0 < g i) ∧
      (∀ i, withConnection (endMark cp cq centerFrame.1) (Z i)) ∧
      (∀ x : Base, ∀ w : Fin 4 → (endMark cp cq centerFrame.1).TV x,
         (∑ i, (g i:ℝ) * wedgeHalf (endMark cp cq centerFrame.1) (Z i) x w) =
          (endMark cp cq centerFrame.1).formAt x w) ∧
      ∀ t : ℝ, 0 < 1-3*t^2 →
      (fibre ℝ).plane (axisNormal t) = alpha t • inputForm (epsilon t) ∧
      (∀ i, primitive A ((fibre ℝ).invPlane (axisNormal t)) (overR (Z i))) ∧
      (∑ i, (g i:ℝ) * energy ((fibre ℝ).metric cp cq (axisNormal t)) (overR (Z i))) =
        4096000 := by
  obtain ⟨I,inst,Z,g,p,e,m⟩ := chosen.toTriple.toOrtho.sharedLines qLine qBasis.1
  have a : tail6 cp ∈ pairSpace line ray0 := by rw [zeros.1]; exact Submodule.zero_mem _
  have b : tail6 cq ∈ pairSpace line ray0 := by rw [zeros.2.1]; exact Submodule.zero_mem _
  have k (i) : atPoint (endMark cp cq centerFrame.1) (overR (Z i)) := by
    obtain ⟨f,_⟩ := ((m cp cq ch centerFrame a b
      (by rw [zeros.2.2]; exact Submodule.zero_mem _)).1 i).1
    exact f
  refine ⟨I,inst,Z,g,p,fun i => connected (k i),tensorToTangent Z g k e,?_⟩
  intro t ht
  have d := m cp cq _ ⟨centerFrame.1,axisFrame t ht⟩ a b (lineTilt t)
  rw [←standardAxis]
  exact ⟨axisForm _,fun i => (d.1 i).2,d.2⟩

end
end KSGram
