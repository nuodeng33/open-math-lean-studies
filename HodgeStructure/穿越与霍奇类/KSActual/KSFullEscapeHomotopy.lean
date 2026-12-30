import KSFullEscapeMap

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

theorem equation (i : ℤ) :
    (show piece p S A i →ₗ[R p] piece p S A i from LinearMap.id) =
      (send (KSSections.moves u) (show i-1+1=i by omega) p).comp
        (send r.homotopy (show i+(-1)=i-1 by omega) p) +
      (send r.homotopy (show i+1+(-1)=i by omega) p).comp
        (send (KSSections.moves u) rfl p) +
      (send r.backward (add_zero i) p).comp (send r.forward (add_zero i) p) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,a,rfl⟩ := present x
  simp only [LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,sent]
  rw [←added,←added]
  apply KSPin.eq.mpr
  filter_upwards with z
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + r.ι (r.π (f z))) (r.cone z (f z)).symm)

def homotopy : Homotopy (𝟙 (stalk u p)) (collapse u v p r ≫ includeFirst u v p r) :=
  (Cochain.equivHomotopy _ _).symm ⟨KSJet.cochain u u r.homotopy p,by
    apply Cochain.ext₀
    intro i
    rw [Cochain.add_v,δ_v (-1) 0 (neg_add_cancel 1) _ i i (add_zero i) (i-1) (i+1) rfl rfl,
      Int.negOnePow_zero,one_smul,Cochain.ofHom_v,Cochain.ofHom_v,
      KSJet.derivative u p (show i-1+1=i by omega),KSJet.derivative u p (show i+1=i+1 from rfl)]
    exact ModuleCat.hom_ext (equation u p r i)⟩

def equivalence : HomotopyEquiv (stalk u p) (stalk v p) where
  hom := collapse u v p r
  inv := includeFirst u v p r
  homotopyHomInvId := (homotopy u v p r).symm
  homotopyInvHomId := Homotopy.ofEq (right u v p r)

theorem quasi : QuasiIso (collapse u v p r) := (equivalence u v p r).quasiIso_hom

end
end KSEscape