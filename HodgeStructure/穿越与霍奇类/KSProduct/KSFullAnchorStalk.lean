import KSFullAnchorVector

namespace KSAnchor
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (Cat Object)
open KSPin (R evaluate)
variable {p : V} {K L : Object p} {i : ℤ}

open KSRegular (Model)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {T : Model N} {C : Weight N} {Y : V → N →+ N}

open KSPin (piece value constant)
open KSJet (stalk)

def sample (f : M →ₗ[ℂ] ℂ) (p : V) (S : Model M) (A : Weight M) (i : ℤ) :
    piece p S A i →ₛₗ[evaluate p] ℂ where
  toFun x := f (value x)
  map_add' := by intro x y; rw [KSPin.valAdd,map_add]
  map_smul' := by intro r x; rw [KSPin.valScale,map_smul]

theorem mark (u : KSSections.Complex S A X) (h : fixed A X p i) :
    Nonempty (Mark (stalk u p) i) := by
  obtain ⟨x,t,e,n⟩ := h
  obtain ⟨f,y,c⟩ := separate u x n
  let v : A i := ⟨x,t⟩
  refine ⟨⟨constant p S v,sample f p S A i,?_,?_,?_⟩⟩
  · change f (value (constant p S v))=1
    rw [KSPin.valConst]
    exact y
  · intro j w
    rw [KSJet.derivative u p w]
    change KSPin.send (KSSections.moves u) w p (constant p S v) = 0
    rw [constant,KSPin.sent]
    change _=KSPin.mk (KSPin.allConst p S (0:A j))
    exact KSPin.eq.mpr (Filter.Eventually.of_forall e)
  intro j w z
  rw [KSJet.derivative u p w]
  change f (value (KSPin.send (KSSections.moves u) w p z))=0
  erw [KSPin.valSend]
  exact c _

theorem visible {F : KSTranslate.Transport M} (k : Fin 6) (u : KSDown.Stage S A X F)
    (h : fixed A X p i) : sees k p (KSSite.object k u) i := by
  obtain ⟨a⟩ := mark u.space h
  exact ⟨along (KSConductor.identify k p u) a⟩

theorem moved {F : KSTranslate.Transport M} (τ : KSTurning.Twist)
    (a : KSRealign.stable S) (k : Fin 6) (u : KSDown.Stage S A X F)
    (h : fixed A X (τ.axis.f p) i) :
    sees k p (KSSite.object k (KSRealign.stage τ a u)) i :=
  visible k _ (substitute τ.axis.f h)

end
end KSAnchor