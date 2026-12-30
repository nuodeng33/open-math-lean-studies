import KSFullLocusConstant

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

open KSKoszul (D bottom)
theorem topSingle (x : M) : bottom x ∈ KSSlot.single M 1 := by
  intro a h
  fin_cases a <;> norm_num [KSSlot.position] at h <;> rfl

theorem topPair : bottom (bottom (1:ℂ)) ∈ KSSlot.paired ℂ 2 := by
  apply KSSlot.access.mpr
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [KSSlot.position] at h <;> rfl

theorem closeSingle (b : Bool) (z : V) (j : Period) (x : M) :
    KSDeflate.onePlain b M z j (bottom x)=0 :=
  KSKoszul.restrictClosed _ _

theorem closeDouble (z : V) (j : Γ) :
    KSDeflate.doublePlain z j (bottom (bottom (1:ℂ)))=0 := by
  change KSKoszul.product _ _ (bottom (bottom (1:ℂ)))=0
  funext a
  fin_cases a <;> simp [KSKoszul.product,bottom,D]

theorem zeroSingle {b : Bool} {z : V} {j : Period} (h : j ∈ labels z b) (x : Box M) :
    KSDeflate.onePlain b M z j x=0 := by
  have d : KSBlock.residual z b j=0 := sub_eq_zero.mpr h
  change D (KSBlock.residual z b j) x=0
  rw [d]
  funext a
  fin_cases a <;> simp [D]

theorem zeroPair {z : V} {j : Γ} (h : j ∈ both z) (x : Both ℂ) :
    KSDeflate.doublePlain z j x=0 := by
  have f : KSSingle.coords false (KSPlane.reset j z)=0 := by
    rw [KSUniform.physical]
    exact sub_eq_zero.mpr h.1
  have g : KSSingle.coords true (KSPlane.reset j z)=0 := by
    rw [KSUniform.physical]
    exact sub_eq_zero.mpr h.2
  change KSKoszul.product (KSSingle.coords false (KSPlane.reset j z))
    (KSSingle.coords true (KSPlane.reset j z)) x=0
  rw [f,g]
  funext a b
  fin_cases a <;> fin_cases b <;> simp [KSKoszul.product,D]

end
end KSLocus