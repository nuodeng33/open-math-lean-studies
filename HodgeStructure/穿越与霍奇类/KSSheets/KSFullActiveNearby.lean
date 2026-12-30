import KSFullActivePair

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open KSUnary (first second)
open KSSingle (coords)
open Filter Topology

theorem singleSet (p : V) (b : Bool) :
    ∀ᶠ z in 𝓝 (0:V), ∀ m, m ∈ labels (z+p) b ↔ m ∈ labels p b ∧ KSReframe.normal b z := by
  filter_upwards [shifted p (first b),shifted p (second b)] with z s t m
  rw [KSUnary.locus]
  change ((z (first b)+p (first b), z (second b)+p (second b)) =
    (complex m.1,complex m.2)) ↔
    (p (first b),p (second b)) = (complex m.1,complex m.2) ∧ _
  rw [Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v⟩
    have c : p (first b) = complex m.1 := Classical.byContradiction fun y => s _ y u
    have d : p (second b) = complex m.2 := Classical.byContradiction fun y => t _ y v
    refine ⟨⟨c,d⟩,?_,?_⟩
    · simpa [←c] using u
    simpa [←d] using v
  rintro ⟨⟨c,d⟩,u,v⟩
  rw [u,v,zero_add,zero_add]
  exact ⟨c,d⟩

theorem doubleSet (p : V) :
    ∀ᶠ z in 𝓝 (0:V), ∀ m, m ∈ both (z+p) ↔ m ∈ both p ∧ KSDeck.plane z := by
  filter_upwards [singleSet p false,singleSet p true] with z s t m
  rw [pairing,pairing,s,t,KSUnary.locus,KSUnary.locus]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2.1,h.2.2.2,h.1.2.1,h.1.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.2.2⟩,h.1.2,h.2.1,h.2.2.1⟩⟩

end
end KSActive