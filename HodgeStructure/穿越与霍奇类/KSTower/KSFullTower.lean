import KSFullBranches

namespace KSGrid
open NineTable Finset KSTower
variable {R : Type*} [Ring R]

namespace Pieces
variable {D : Pair R} {C : Corners D Node} (E : Pieces C)

def arrowClasses (X Y : Diagram R) :=
  (∀ e i r, E.blockAt (src e,i) (dst e,i) r (step e • X i (dst e) (src e)) ∉ D.d.range) ∧
  (∀ e i r, E.blockAt (i,dst e) (i,src e) r (step e • Y i (src e) (dst e)) ∉ D.d.range)

theorem liftArrows (X Y : Diagram R) (h : E.arrowClasses X Y) : E.live X Y := by
  intro p q a r
  cases a with
  | left e i =>
    rw [(originalArrows X Y e i).1]
    exact h.1 e i r
  | right e i =>
    rw [(originalArrows X Y e i).2]
    exact h.2 e i r

end Pieces

/-- A finite construction using only the two adjoint identities,
the first-order arrows, their comparisons in cohomology and the
specified incidence. No flat lift is an input. -/
theorem realize {D : Operations R} (g : Green D) (C : Corners g.pair Node) (E : Pieces C)
    (X Y : Diagram R)
    (ex : ∀ b i j, X b i j ∈ D.one ∧ D.d (X b i j) = 0)
    (ey : ∀ b i j, Y b i j ∈ D.one ∧ D.d (Y b i j) = 0)
    (hx : compatible g.pair signed X) (hy : compatible g.pair rev Y)
    (h : crosses g.pair X Y) (hs : C.supported (table X Y)) (hb : E.arrowClasses X Y) :
    ∃ B, B ∈ D.one ∧ D.d B + B*B = 0 ∧
      (∀ i j, height i ≤ height j → C.p i * (B * C.p j) = 0) ∧
      (∀ p q, Arrow p q → ∃ u, u ∈ D.zero ∧
                 C.p q * (B * C.p p) = table X Y q p + D.d u) ∧
      E.forced B ∧
      ∀ S, proper S → E.stableSelection B S → total tangentSum (numerator S) < 0 := by
  obtain ⟨B,b,b₀,b₁,b₂,_⟩ := integrate ⟨D,g.primitiveD,g.primitiveDelta⟩
    C X Y ex ey hx hy h hs
  have survive : E.forced B := fun p q a r =>
    E.nonzero p q r _ B (b₂ q p (raises a)) (E.liftArrows X Y hb p q a r)
  exact ⟨B,b,b₀,b₁,fun p q a => b₂ q p (raises a),survive,E.strict B survive⟩

end KSGrid
