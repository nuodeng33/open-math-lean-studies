import KSFullGramEnergy

namespace KSGram
open KSFull KSClifford
noncomputable section

def phases (u v w z : V6) :=
  zL ℝ ∈ positive (over (pairSpace u v)) ∧
  zL ℝ ∉ closure (products (over (triSpace u v w)) : Set Fourth) ∧
  zL ℝ ∈ positive (fiberAtOne (pairSpace u v)) ∧
  zL ℝ ∈ products (fiberAtOne (triSpace u v w)) ∧
  zL ℝ ∉ closure (positive (fiberAtOne (triSpace u v w))) ∧
  zL ℝ ∉ closure (products (fiberAtOne (fourSpace u v w z)) : Set Fourth)

theorem Quartet.boundaries {u v w z : V6} (o : Quartet u v w z) :
    phases u v w z := by
  rw [phases,sameFiber,sameFiber,sameFiber]
  exact ⟨o.toTriple.toOrtho.positiveAll,o.toTriple.fullBreak,o.toTriple.toOrtho.positiveFixed,
         o.toTriple.productsOnly.1,o.toTriple.productsOnly.2,o.fixedBreak⟩

theorem atAnchor :
    phases line ray0 ray1 ray2 ∧
    (∑ i, (weights i:ℝ) • sq4 (pieces line ray0 i)) = zL ℝ ∧
    ∀ t : ℝ, 0 < 1-3*t^2 →
      (fibre ℝ).plane (axisNormal t) = alpha t • inputForm (epsilon t) ∧
      (∀ i, KSEnergy.primitive A ((fibre ℝ).invPlane (axisNormal t)) (pieces line ray0 i)) ∧
      weightedEnergy ((fibre ℝ).metric cp cq (axisNormal t)) line ray0 = 4096000 :=
  ⟨chosen.boundaries,chosen.toTriple.toOrtho.decomposition,tiltEnergy⟩

end
end KSGram
