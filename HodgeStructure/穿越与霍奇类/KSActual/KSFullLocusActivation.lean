import KSFullLocusSlots

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (onSheet labels both)
variable {J M : Type} [AddCommGroup M] [Module ℂ M]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {p : V} {i : ℤ}

open KSSections
variable {D : V → J → M →+ M}

theorem directSum
    (u : KSSections.Complex (simple (J →₀ M)) (KSLevel.total (fun _ => A))
      (fun z => KSLane.total (D z)))
    (j : J) (t : ∀ x, D p j x=0) {x : M} (m : x ∈ A i) (n : x≠0)
    (c : ∀ z, D z j x=0) : ¬(KSJet.stalk u p).ExactAt i := by
  apply visible u (KSLevel.single _ j i m)
  · intro z
    rw [KSLane.totalAt,c,Finsupp.single_zero]
  rintro ⟨y,w⟩
  have r := DFunLike.congr_fun w j
  rw [KSCrop.atIndex,t,Finsupp.single_eq_same] at r
  exact n r.symm

theorem allLabels
    (u : KSSections.Complex (each J M) (KSLevel.product (fun _ => A))
      (fun z => KSLane.product (D z)))
    (j : J) (t : ∀ x, D p j x=0) {x : M} (m : x ∈ A i) (n : x≠0)
    (c : ∀ z l, D z l x=0) : ¬(KSJet.stalk u p).ExactAt i := by
  have q : (fun _ : J => x) ∈ KSLevel.product (fun _ => A) i := fun _ => m
  apply visible u q
  · exact fun z => funext (c z)
  rintro ⟨y,w⟩
  have r := congrFun w j
  exact n (r.symm.trans (t _))

end
end KSLocus