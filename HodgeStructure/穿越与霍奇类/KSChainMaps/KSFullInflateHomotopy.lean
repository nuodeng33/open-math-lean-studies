import KSFullInflateTransport

namespace KSInflate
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

def pair (K : KSModel.Tensor B C (model A z)) (H : (grid A).Total) :=
  K.realizes 5 (read T m z H)

theorem same {F G H : (grid A).Total}
    (K : KSModel.Tensor B C (model A z)) (h : (grid A).hom 3 H)
    (r : (nerve U.data).cech.D H = F-G) (x : KSBar.Group M) :
    C.D (K.realizes 4 (read T m z H) x) + K.realizes 4 (read T m z H) (B.D x) =
      pair T m z K F x - pair T m z K G x := by
  refine K.equal 4 (F:=read T m z F) (G:=read T m z G) (H:=read T m z H)
    (grading T m z (d:=1) h) (missing T m z h) ?_ x
  rw [different,r]
  funext p w
  exact map_sub (observe T m z p w) _ _

theorem synchronized {F G : (grid A).Total}
    (e : (nerve U.data).cech.EqualNonzero F G) :
    ∃ H : (grid A).Total, (grid A).hom 3 H ∧ (nerve U.data).cech.D H = F-G ∧
      (∀ p a s m z i j,
        T.U a (KSPlane.sector m z) (read T m z H p (addAll a s) i j) =
          read T (m+a.1) (KSDeck.shift a.2 z) H p s i j) ∧
      (∀ p s m i j, KSDeck.reg (fun z => read T m z H p s i j)) ∧
      (∀ m z {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
          (B : KSBar.Complex X) (C : KSBar.Complex Y) (K : KSModel.Tensor B C (model A z)) x,
        C.D (K.realizes 4 (read T m z H) x) + K.realizes 4 (read T m z H) (B.D x) =
          pair T m z K F x - pair T m z K G x) := by
  obtain ⟨H,h,r⟩ := e.1
  exact ⟨H,h,r,fun p a s m z => equivariance T m z H p a s,
    fun p s m => regular T m H p s,by intros; apply same T _ _ _ h r⟩

end
end KSInflate