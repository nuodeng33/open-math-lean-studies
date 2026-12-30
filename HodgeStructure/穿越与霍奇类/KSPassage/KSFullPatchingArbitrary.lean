import KSFullPatchingInverse

namespace KSPatching
open KSProjection KSInvariant KSRegular KSTranslate KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSSections (Open degree)
open KSLevel (Weight)
open KSPatch (D)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {k : Fin 6} {Ω Ψ Θ : Domain} {U : Open}
    {S : Model M} {T : Model N} {R : Model P} {i j d : ℤ}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : Transport M} {G : Transport N} {H : Transport P}

variable (h : Sheet k Ω U) (u : Stage S A X F) (v : Stage T B Y G)

/-- Transport an arbitrary map, including any hypothetical homotopy.
Only module-linearity is required. No choice of formula for it is used. -/
def localize (L : fixed k Ω u i →ₗ[functions Ω] fixed k Ω v j) :
    degree U S A i →ₗ[KSSections.ring U] degree U T B j where
  toFun x := read h v j (L (inject h u i x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    rw [map_smulₛₗ,map_smul,map_smulₛₗ]
    change chartEquiv h ((chartEquiv h).symm a) • _ = a • _
    rw [RingEquiv.apply_symm_apply]

theorem atPoint (L : fixed k Ω u i →ₗ[functions Ω] fixed k Ω v j) (x : degree U S A i) (z : U) :
    (localize h u v L x).val z=(L (inject h u i x)).val.val (h.up z) := rfl

theorem afterDifferential
    (L : fixed k Ω u (i+1) →ₗ[functions Ω] fixed k Ω v j) (x : degree U S A i) (z : U) :
    (localize h u v L (KSSections.boundary u.space U i x)).val z=
      (L (differential u k Ω i (inject h u i x))).val.val (h.up z) := by
  rw [atPoint,KSSections.boundary,expands h u u _ u.equiv.chain]
  rfl

theorem preserved (x : degree U S A i) (z : U) : (inject h u i x).val.val (h.up z)=x.val z :=
  congrFun (congrArg Subtype.val (after h u x)) z

end
end KSPatching