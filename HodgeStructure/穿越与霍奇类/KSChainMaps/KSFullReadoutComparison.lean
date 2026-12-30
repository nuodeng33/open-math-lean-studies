import KSFullReadoutMorphism

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {B : KSBar.Complex M} {C : KSBar.Complex N}
open KSInflate (read model pair)

variable {E : V → KSBar.Complex M} {G : V → KSBar.Complex N}
  (L : ∀ p, KSModel.Tensor (E p) (G p) (model A p))

def paired (X Y : (grid A).Total) :=
  witnessed T L X ∧ witnessed T L Y ∧
  ∃ H : (grid A).Total, (grid A).hom 3 H ∧ (nerve U.data).cech.D H = X-Y ∧
    (∀ p a s m z i j,
      T.U a (KSPlane.sector m z) (read T m z H p (addAll a s) i j) =
        read T (m+a.1) (KSDeck.shift a.2 z) H p s i j) ∧
    (∀ p s m i j, KSDeck.reg (fun z => read T m z H p s i j)) ∧
    (∀ m z x,
      (G z).D ((L z).realizes 4 (read T m z H) x) +
        (L z).realizes 4 (read T m z H) ((E z).D x) =
        pair T m z (L z) X x - pair T m z (L z) Y x)

theorem compared {X Y : (grid A).Total} {F R : V → A}
    (a : T.actual F X) (b : T.actual R Y)
    (u : KSDeck.Data.along F R) (h : ∀ z, KSDeck.plane z → F z≠0)
    (t : ∀ z, KSDeck.plane z → test z (L z))
    (e : (nerve U.data).cech.EqualNonzero X Y) : paired T L X Y := by
  obtain ⟨H,f,g,d,r,k⟩ := KSInflate.synchronized T e
  have j (z : V) (p : KSDeck.plane z) : R z ≠ 0 := by rw [←u z p]; exact h z p
  exact ⟨nontrivial T L a h t,nontrivial T L b j t,H,f,g,d,r,
    fun m z => k m z _ _ (L z)⟩

theorem localNull {X Y : (grid A).Total} (h : paired T L X Y) (m : Γ) (z : V) :
    KSModel.null (E z) (G z) (pair T m z (L z) X - pair T m z (L z) Y) := by
  obtain ⟨H,_,_,_,_,q⟩ := h.2.2
  exact ⟨(L z).realizes 4 (read T m z H),fun x => (q m z x).symm⟩

end
end KSReadout