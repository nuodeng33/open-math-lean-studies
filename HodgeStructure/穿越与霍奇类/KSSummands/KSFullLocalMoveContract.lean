import KSFullLocalMoveLinear

namespace KSLocalMove
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {p : V} {i j d : ℤ}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : V → M →+ N} {G : V → M →+ M}

/-- A chart contraction is permitted to depend on the base point. -/
def contracts (p : V) (S : Model M) (A : Weight M) (X : V → M →+ M) :=
  ∃ G, acts p S S A A (-1) G ∧ ∀ᶠ z in 𝓝 p, ∀ x, X z (G z x) + G z (X z x) = x

variable (u : KSSections.Complex S A X) (a : acts p S S A A (-1) G)
    (c : ∀ᶠ z in 𝓝 p, ∀ x, X z (G z x)+G z (X z x)=x)

include c in
theorem homIdentity (i : ℤ) :
    (send a (show i+1+(-1)=i by omega)).comp
        (KSPin.send (KSSections.moves u) (show i+1=i+1 from rfl) p) +
      (KSPin.send (KSSections.moves u) (show i-1+1=i by omega) p).comp
        (send a (show i+(-1)=i-1 by omega)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨_,h,rfl⟩ := present x
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.id_apply,
    KSPin.sent,KSLocalMove.sent,KSLocalMove.sent,KSPin.sent,←added]
  apply eq.mpr
  filter_upwards [c] with z a'
  exact (add_comm _ _).trans (a' _)

def lower (i j : ℤ) : (KSJet.stalk u p).X i ⟶ (KSJet.stalk u p).X j :=
  if e : j+1=i then ModuleCat.ofHom (send a (show i+(-1)=j by omega)) else 0

def hom (e : ∀ᶠ z in 𝓝 p, ∀ x, X z (G z x)+G z (X z x)=x) : Homotopy (𝟙 (KSJet.stalk u p)) 0 where
  hom := lower u a
  zero i j h := by
    change ¬j+1=i at h
    erw [lower,dite_eq_right h]
  comm i := by
    have s : i-1+1=i := by omega
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i from s),
      HomologicalComplex.id_f, HomologicalComplex.zero_f,add_zero,
      KSJet.derivative u p rfl,KSJet.derivative u p s]
    erw [lower,dite_eq_left rfl,lower,dite_eq_left s]
    apply ModuleCat.hom_ext
    exact (homIdentity u a e i).symm

theorem contracts.gives (w : contracts p S A X) : Nonempty (Homotopy (𝟙 (KSJet.stalk u p)) 0) := by
  obtain ⟨G,a,c⟩ := w
  exact ⟨hom u a c⟩

end
end KSLocalMove