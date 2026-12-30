import KSFullPartialRetraction

namespace KSPartial
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (stalk)
open KSRegular (Model)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {p : V}

variable (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (r : Retract p S A X T B Y)
open KSEscape (arrow)

def collapse := arrow u v p r.forward (fun z x => (r.pro z x).symm)
def includeFirst := arrow v u p r.backward r.sec

theorem right :
    includeFirst u v r ≫ collapse u v r = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨f,a,rfl⟩ := present x
  change send r.forward (add_zero i) p (send r.backward (add_zero i) p (mk a))=mk a
  rw [sent,sent]
  exact KSPin.eq.mpr (Filter.Eventually.of_forall fun z => r.split (f z))


theorem equation (i : ℤ) :
    (show piece p S A i →ₗ[R p] piece p S A i from LinearMap.id) =
      (KSLocalMove.send r.homotopy (show i+1+(-1)=i by omega)).comp
        (send (KSSections.moves u) (show i+1=i+1 from rfl) p) +
      (send (KSSections.moves u) (show i-1+1=i by omega) p).comp
        (KSLocalMove.send r.homotopy (show i+(-1)=i-1 by omega)) +
      (send r.backward (add_zero i) p).comp (send r.forward (add_zero i) p) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,a,rfl⟩ := present x
  simp only [LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,sent,KSLocalMove.sent]
  rw [←added,←added]
  apply KSPin.eq.mpr
  filter_upwards [r.cone] with z b
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + r.ι (r.π (f z))) ((add_comm _ _).trans (b (f z))).symm)

end
end KSPartial