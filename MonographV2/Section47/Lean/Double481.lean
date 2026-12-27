import SignChange481

/-! Carry a point class through two chart paths. Opposite orientation signs
at their two intersections force twice the point class to vanish. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set
noncomputable section

theorem double_zero {X : Type} [TopologicalSpace X] [T2Space X]
    (D : Set X) (hD : IsClosed D)
    (φ ψ : OpenPartialHomeomorph X SignModel)
    (S T : Set X) (hS : IsPreconnected S) (hT : IsPreconnected T)
    (x y : X) (hx : x ∈ S) (hx' : x ∈ T) (hy : y ∈ S) (hy' : y ∈ T)
    (hs : S ⊆ φ.source) (ht : T ⊆ ψ.source)
    (ho : ∀ z ∈ S, z ∉ D) (ho' : ∀ z ∈ T, z ∉ D)
    (A B : SignModel ≃L[ℝ] SignModel)
    (ha : HasFDerivAt (ψ ∘ φ.symm) A.toContinuousLinearMap (φ x))
    (hb : HasFDerivAt (ψ ∘ φ.symm) B.toContinuousLinearMap (φ y))
    (ha' : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)
    (hb' : LinearMap.det B.toLinearEquiv.toLinearMap < 0) :
    ∃ g : relInt D 25, g + g = 0 ∧
      ∀ a : relInt (X := X) {x}ᶜ 25, ∃ m : ℤ, m • g = extendAt D 25 x (ho x hx) a := by
  have a := signedPoint_change φ ψ x (hs hx) (ht hx') A ha
  have b := signedPoint_change φ ψ y (hs hy) (ht hy') B hb
  rw [ite_eq_left ha'] at a
  rw [ite_eq_right (not_lt.mpr hb'.le)] at b
  have hf := signedPoint_across D hD φ hS hs ho hx hy
  have hg := signedPoint_across D hD ψ hT ht ho' hx' hy'
  rw [a, b, map_neg, ← hf] at hg
  refine ⟨extendAt D 25 x (ho x hx) (signedPoint φ x (hs hx)), ?_, ?_⟩
  · exact eq_neg_iff_add_eq_zero.mp hg
  · intro u
    obtain ⟨m, hm⟩ := signedPoint_generates φ x (hs hx) u
    exact ⟨m, by rw [← map_zsmul, hm]⟩

#print axioms double_zero
end
end MultiplicationBudget.DropUnion.Twisted481
