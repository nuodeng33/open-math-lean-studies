import KSFullCovOverlap

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {U : Type*} (C : KSKoszul.Chart) (G : U → C.M ≃ₗ[C.R] C.M)

/-- Arbitrary local lifts of the two coefficients may differ from the displayed
ones by any element of the four normal parameters' ideal. -/
def realized (A B : U → C.M) :=
  ∀ f g : U → C.M, (∀ u, combined C.f C.g (f u-A u)) →
    (∀ u, combined C.f C.g (g u-B u)) →
    ∃ x y, (nerve C G).cech.Cycle x ∧ (nerve C G).cech.Cycle y ∧
     x 0 = rows C f ∧ y 0 = rows C g ∧ (nerve C G).cech.EqualNonzero x y

theorem classOf [Nonempty U] (A B : U → C.M) (a b : C.M) (same : a=b)
    (nz : ¬combined C.f C.g a) (p : ∀ u, G u a = A u) (q : ∀ u, G u b = B u) :
    realized C G A B := by
  intro f g h e
  subst b
  have h₁ (u : U) : combined C.f C.g (f u-G u a) := by rw [p];exact h u
  have h₂ (u : U) : combined C.f C.g (g u-G u a) := by rw [q];exact e u
  have hv : (reps U C).same (rows C f) (rows C g) := by
    intro i
    change combined C.f C.g (f (i 0)-g (i 0))
    simpa only [sub_sub_sub_cancel_right] using combinedSub (h₁ (i 0)) (h₂ (i 0))
  have liv : (reps U C).live (rows C f) := by
    obtain ⟨u⟩ := ‹Nonempty U›
    refine ⟨fun _ => u,?_⟩
    intro h₀
    have hn := combinedSub (show combined C.f C.g (f u) from h₀) (h₁ u)
    rw [sub_sub_cancel,codim] at hn
    exact nz hn
  obtain ⟨x,y,hx,hy,u,v,z,_⟩ := (nerve C G).cech.sameClassExists
    (fun _ => endSlot _) (fun _ => endSlot _) hv liv (raw C G f a h₁)
  exact ⟨x,y,hx,hy,u,v,z⟩

theorem actualClass (A B : U → C.M) (h : realized C G A B) :
    ∃ x y, (nerve C G).cech.Cycle x ∧ (nerve C G).cech.Cycle y ∧
      x 0 = rows C A ∧ y 0 = rows C B ∧ (nerve C G).cech.EqualNonzero x y :=
  h A B (fun u => by rw [sub_self];exact combinedZero _ _)
    (fun u => by rw [sub_self];exact combinedZero _ _)

end
end KSCov