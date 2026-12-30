import KSFullRadialLeg

namespace KSRadial
open KSKoszul KSOperator KSSlot KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

open KSLevel (Hom Weight)
open KSDeck (V Γ)
open KSPlane (Lift grid)
open KSSingle (coords)
open KSSplice (leg firstMap lastMap)
variable (z : V) (b : Bool)

variable [FiniteDimensional ℂ P] {U : KSDeck.System P} (T : Lift U) (m : Γ)
    {S : KSBar.Complex M} {Q : KSBar.Complex N} {X : Weight M} {Y : Weight N}
    {K : KSModel.Tensor S Q (KSInflate.model P z)}

theorem homogeneous (h : Compatible X S) (p : balanced X Y (paired P) K)
    {d : ℕ} {H : (grid P).Total} (e : (grid P).hom (d+2) H) (n : ℕ) :
    Hom (group X) (group Y) d (K.realizes n (KSInflate.read T m z H)) :=
  acts h p (bothRead T m z e) n

theorem homotopy (h : Compatible X S) (p : balanced X Y (paired P) K)
    {H : (grid P).Total} (e : (grid P).hom 3 H) :
    Hom (group X) (group Y) 1 (K.realizes 4 (KSInflate.read T m z H)) :=
  homogeneous z T m h p (d:=1) e 4

theorem product (h : Compatible X S) (p : balanced X Y (paired P) K)
    {H : (grid P).Total} (e : (grid P).hom 4 H) :
    Hom (group X) (group Y) 2 (K.realizes 5 (KSInflate.read T m z H)) :=
  homogeneous z T m h p (d:=2) e 5

end
end KSRadial