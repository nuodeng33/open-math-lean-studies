import KSFullSummandSum

namespace KSSummand
open KSUniform KSKoszul KSHomotopy
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSDeck (Γ)
open KSSeed (Period)
variable (p : V) (b : Bool)

theorem single (M : Type) [AddCommGroup M] [Module (R Period) M] :
    ∃ a c : R Period,
      relation (D (singlePair p b)) (D (singlePair p b))
        (once (includeSmall (J:=Period) (M:=M))) (once (restrict (labelsFinite p b)))
        (lower a c) (lower a c) := by
  obtain ⟨a,c,r⟩ := oneInverse p b (id:Period → Period)
  exact ⟨a,c,oneRetract _ _ _ (opposite (labelsFinite p b)) (composite _)
    (singlePair p b) a c r⟩

theorem paired (M : Type) [AddCommGroup M] [Module (R Γ) M] :
    ∃ a b' c d : R Γ,
      relation (product (KSUniform.f p) (KSUniform.g p))
        (product (KSUniform.f p) (KSUniform.g p))
        (KSHomotopy.both (includeSmall (J:=Γ) (M:=M)))
        (KSHomotopy.both (restrict (bothFinite p)))
        (two a b' c d) (two a b' c d) := by
  obtain ⟨a,b',c,d,r⟩ := twoInverse p
  exact ⟨a,b',c,d,twoRetract _ _ _ (opposite (bothFinite p)) (composite _)
    _ _ a b' c d r⟩

theorem oneBounds {M : Type} [AddCommGroup M] [Module (R Period) M]
    (x : Box (Small Period M)) (h : D (singlePair p b) x=0) :
    (∃ y : Box M, D (singlePair p b) y = once includeSmall x) ↔
      ∃ y, D (singlePair p b) y = x := by
  obtain ⟨a,c,r⟩ := single p b M
  exact reflects _ _ r (plusD _) h

theorem bothBound {M : Type} [AddCommGroup M] [Module (R Γ) M]
    (x : Both (Small Γ M)) (h : product (KSUniform.f p) (KSUniform.g p) x=0) :
    (∃ y : Both M, product (KSUniform.f p) (KSUniform.g p) y =
      KSHomotopy.both includeSmall x) ↔
      ∃ y, product (KSUniform.f p) (KSUniform.g p) y = x := by
  obtain ⟨a,b',c,d,r⟩ := paired p M
  exact reflects _ _ r (productAdd _ _) h

end
end KSSummand