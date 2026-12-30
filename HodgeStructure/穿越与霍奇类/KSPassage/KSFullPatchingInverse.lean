import KSFullPatchingHolomorphic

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

theorem faithful (i : ℤ) : Function.Injective (read h u i) :=
  Function.LeftInverse.injective (retract h u)

theorem allSections (i : ℤ) : Function.Surjective (read h u i) :=
  Function.RightInverse.surjective (rightInv h u)

def inject (i : ℤ) :
    degree U S A i →ₛₗ[(chartEquiv h).symm.toRingHom] fixed k Ω u i where
  toFun := write h u i
  map_add' x y := by
    apply faithful h u i
    rw [map_add,rightInv,rightInv,rightInv]
  map_smul' a x := by
    apply faithful h u i
    rw [map_smulₛₗ,rightInv,rightInv]
    change a • x = chartEquiv h ((chartEquiv h).symm a) • x
    rw [RingEquiv.apply_symm_apply]

theorem after (x : degree U S A i) : read h u i (inject h u i x)=x := rightInv h u x

theorem prior (x : fixed k Ω u i) : inject h u i (read h u i x)=x := retract h u x

theorem commutes {f : V → M →+ N} (p : KSSections.Map S T A B d f)
    (q : intertwines F G f) (x : fixed k Ω u i) :
    read h v (i+d) (send u v p q k Ω i x)=KSSections.send p U i (read h u i x) := rfl

theorem expands {f : V → M →+ N} (p : KSSections.Map S T A B d f)
    (q : intertwines F G f) (x : degree U S A i) :
    inject h v (i+d) (KSSections.send p U i x)=send u v p q k Ω i (inject h u i x) := by
  apply faithful h v (i+d)
  rw [after,commutes,after]

end
end KSPatching