import KSFullBandsProduct

namespace KSBands
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

open KSOperator KSSplice
open KSSingle (coords)
variable (c : ℂ)

variable (b : Bool) (t : V → V) (f : V → ℂ × ℂ)

theorem entered :
    Stable (fun z => KSImplement.outgoing (X:=M) (Y:=N) (f z)) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fromScale (M:=M) (N:=N)⟩

theorem received :
    Stable (fun z => KSImplement.incoming (X:=M) (Y:=N) (f z)) :=
  ⟨fun _ => rfl,fun _ _ => rfl,intoScale (M:=M) (N:=N)⟩

theorem certify {S : V → KSBar.Complex M} {T : V → KSBar.Complex N}
    {W : V → KSBar.Complex R} (K : ∀ z, KSModel.Tensor (S z) (T z) (W z))
    (e : ∀ z, (S z).P=(S 0).P)
    (q : R → M →ₗ[ℂ] N) (r : ∀ z u, (K z).read u=(q u).toAddMonoidHom)
    (m : ∀ (a : ℂ) u x, q (a • u) x=a • q u x) :
    Stable K := by
  refine ⟨e,fun z u => (r z u).trans (r 0 u).symm,?_⟩
  intro a u x
  rw [r,r]
  exact m a u x

theorem pairParity (f g a b : ℂ × ℂ) :
    (KSShift.two ℂ f g).P = (KSShift.two ℂ a b).P := rfl

theorem removed :
    Stable (fun z => KSSplice.drop (X:=M) (t z) b) :=
  certify (fun z => KSSplice.drop (X:=M) (t z) b)
    (fun _ => pairParity _ _ _ _) (KSDg.first (R:=ℂ) b)
    (fun z u => dropValue (t z) b u) (fun c => dropScale c b)

theorem inserted :
    Stable (fun z => KSSplice.join (X:=M) (t z) b) :=
  certify (fun z => KSSplice.join (X:=M) (t z) b)
    (fun _ => rfl) (KSDg.last b)
    (fun z u => joinValue (t z) b u) (fun c => joinScale c b)

theorem first :
    Stable (fun z => firstMap (t z) M) :=
  ⟨fun _ => pairParity _ _ _ _,fun _ _ => rfl,sourceScale (M:=M)⟩

theorem last :
    Stable (fun z => lastMap (t z) M) :=
  ⟨fun _ => rfl,fun _ _ => rfl,targetScale (M:=M)⟩

theorem through :
    Stable (fun z => cross (X:=M) (Y:=N) (t z) b) :=
  certify (fun z => cross (X:=M) (Y:=N) (t z) b)
    (fun _ => rfl) (fun x => middleMap (choose b x))
    (fun z u => crossValue (t z) b u) (by
      intro c u x
      rw [chooseScale]
      exact middleScale c _ _)

end
end KSBands