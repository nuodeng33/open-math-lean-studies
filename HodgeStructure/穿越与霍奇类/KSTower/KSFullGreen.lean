import KSFullTwoDiff

namespace KSTower

variable {R : Type*} [Ring R]

/-- Algebraic part of a common Green operator and adjoint identities.
The two projections only extract the indicated homogeneous degree. -/
structure Green (D : Operations R) where
  G : R →+ R
  H : R →+ R
  a : R →+ R
  b : R →+ R
  p₀ : R →+ R
  p₂ : R →+ R
  degreeZero : ∀ x, p₀ x ∈ D.zero
  degreeTwo : ∀ x, x ∈ D.two → p₂ x = x
  grades : ∀ x, D.d (D.δ (p₀ x)) = p₂ (D.d (D.δ x))
  harmonicD : ∀ x, H (D.d x) = 0
  harmonicDelta : ∀ x, H (D.δ x) = 0
  commuteD : ∀ x, G (D.d x) = D.d (G x)
  commuteDelta : ∀ x, G (D.δ x) = D.δ (G x)
  antiD : ∀ x, a (D.δ x) = -D.δ (a x)
  antiDelta : ∀ x, b (D.d x) = -D.d (b x)
  laplacians : ∀ x, D.d (a x) + a (D.d x) = D.δ (b x) + b (D.δ x)
  resolution : ∀ x, D.d (a (G x)) + a (D.d (G x)) + H x = x

namespace Green
variable {D : Operations R} (g : Green D)

include g

theorem primitiveD {z : R} (hz : z ∈ D.two) (h : D.δ z = 0) (e : ∃ x, D.d x = z) :
    ∃ u, u ∈ D.zero ∧ D.d (D.δ u) = z := by
  obtain ⟨x,rfl⟩ := e
  have j := g.resolution (D.d x)
  rw [g.laplacians, g.harmonicD,←g.commuteDelta,h,map_zero,map_zero,add_zero,add_zero,
      g.commuteD,g.antiDelta,map_neg,←D.ant] at j
  exact ⟨_,g.degreeZero (g.b (g.G x)),by rw [g.grades,j,g.degreeTwo _ hz]⟩

theorem primitiveDelta {z : R} (hz : z ∈ D.two) (h : D.d z = 0) (e : ∃ x, D.δ x = z) :
    ∃ u, u ∈ D.zero ∧ D.d (D.δ u) = z := by
  obtain ⟨x,rfl⟩ := e
  have j := g.resolution (D.δ x)
  rw [g.harmonicDelta,←g.commuteD,h,map_zero,map_zero,add_zero,add_zero,
      g.commuteDelta,g.antiD] at j
  exact ⟨_,g.degreeZero (-g.a (g.G x)),by rw [g.grades,map_neg,j,g.degreeTwo _ hz]⟩

def pair : Pair R := ⟨D,g.primitiveD,g.primitiveDelta⟩

end Green
end KSTower
