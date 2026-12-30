import KSFullDeflateEquivariant

namespace KSEscape
open CategoryTheory CochainComplex.HomComplex KSPin KSDeflate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

open KSJet (stalk)
variable (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y) (p : V)
    (r : Retract S A X T B Y)

variable {g : M →+ N} (m : KSSections.Map S T A B 0 (fun _ => g))
    (h : ∀ z x, Y z (g x)=g (X z x))

include h in
theorem intertwining (i : ℤ) :
    (send (KSSections.moves v) (show i+1=i+1 from rfl) p).comp (send m (add_zero i) p) =
      (send m (add_zero (i+1)) p).comp (send (KSSections.moves u) rfl p) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,a,rfl⟩ := present x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,sent,sent,sent,sent]
  exact KSPin.eq.mpr (Filter.Eventually.of_forall fun z => h z (f z))

def arrow : stalk u p ⟶ stalk v p where
  f i := ModuleCat.ofHom (send m (add_zero i) p)
  comm' := by
    intro i j a
    change i+1=j at a
    subst j
    rw [KSJet.derivative v p rfl,KSJet.derivative u p rfl]
    exact ModuleCat.hom_ext (intertwining u v p m h i)

def collapse := arrow u v p r.forward (fun z x => (r.pro z x).symm)
def includeFirst := arrow v u p r.backward r.sec

theorem right :
    includeFirst u v p r ≫ collapse u v p r = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨f,a,rfl⟩ := present x
  change send r.forward (add_zero i) p (send r.backward (add_zero i) p (mk a))=mk a
  rw [sent,sent]
  exact KSPin.eq.mpr (Filter.Eventually.of_forall fun z => r.split (f z))

end
end KSEscape