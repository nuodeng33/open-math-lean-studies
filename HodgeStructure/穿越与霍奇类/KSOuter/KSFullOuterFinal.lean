import KSFullOuterConnected

namespace KSOuter.Atlas
open KSSeed Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Eight := Fin 4 ⊕ Fin 4

theorem allComponents (s t : Vertex)
    (u : Ambient Eight) (hu : levelAt (pair s t) u)
    (v : (active s ⊕ active t) → Pair) (L : Multiplier Eight) :
    let S := pair s t
    let F := S.factors (jointSeeds s t) v (handed s t)
    ContMDiffVectorBundle ω (Column (active s ⊕ active t))
      (bundle F L).Fiber 𝓘(ℂ,Ambient Eight) ∧
    (∀ x, Module.finrank ℂ ((bundle F L).Fiber x) =
      2^(4-2*level s) * 2^(4-2*level t)) ∧
    (leaf S u = connectedComponentIn (levelSet S) (project u)) ∧
    (∀ f : ∀ x, EndFibre F L x, holomorphicOn F L S u f →
      ∃ c : ℂ, ∀ x ∈ connectedComponentIn (levelSet S) (project u),
        ∀ z : (bundle F L).Fiber x, f x z = c • z) ∧
    Simple (S.transported u (jointSeeds s t) v (handed s t)) L ∧
    S.property := by
  have p := pairChart s t u v L
  refine ⟨vector _ _,?_,component _ u hu,?_,p.2.2.1,p.2.2.2⟩
  · intro x
    rw [dimension]
    simp [active,pow_add]
  exact fun f => onEachComponent _ _ hu _ _ _ _ f

theorem nonempty (s t : Vertex) : levelAt (pair s t) 0 := by
  intro _ _
  simp [lambda]
  exact map_zero quotient

end
end KSOuter.Atlas