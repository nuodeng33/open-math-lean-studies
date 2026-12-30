import KSFullSpliceEntries

namespace KSSplice
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSSingle (coords)
open KSShift (two plain source)
open KSImplement (incoming outgoing)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

abbrev firstMap (A : Type) [AddCommGroup A] [Module ℂ A] :=
  KSImplement.source (X:=A) (coords false z) (coords true z)

abbrev lastMap (A : Type) [AddCommGroup A] [Module ℂ A] :=
  KSImplement.target (X:=A) (coords false z) (coords true z)

theorem initial {x : Word → Box X} {y : Word → Box (X →ₗ[ℂ] Y)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (H : ℕ → Word → Both Y)
    (h : ∀ n s, sourceMap (R:=ℂ) (H n s) =
      KSDg.full (KSDg.first (R:=ℂ) b) fromOne x y n s) :
    (leg (outgoing (coords (!b) z)) y).comp (leg (drop z b) x) =
      (firstMap z Y).realizes 5 H :=
  binary (drop z b) (outgoing (coords (!b) z)) (firstMap z Y)
    (KSDg.first (R:=ℂ) b) fromOne (dropValue z b) (fun _ => rfl) x y H a c
    (fun n s => congrArg LinearMap.toAddMonoidHom (h n s))

theorem through {x : Word → Box (X →ₗ[ℂ] Y)} {y : Word → Box (Y →ₗ[ℂ] Z)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (H : ℕ → Word → Both (X →ₗ[ℂ] Z))
    (h : ∀ n s, middleMap (choose b (H n s)) =
      KSDg.full fromOne intoOne x y n s) :
    (leg (incoming (coords (!b) z)) y).comp (leg (outgoing (coords b z)) x) =
      (cross z b).realizes 5 H :=
  binary (outgoing (coords b z)) (incoming (coords (!b) z)) (cross z b)
    fromOne intoOne (fun _ => rfl) (fun _ => rfl) x y H a c
    (fun n s => (crossValue z b _).trans (congrArg LinearMap.toAddMonoidHom (h n s)))

theorem terminal {x : Word → Box (X →ₗ[ℂ] Y)} {y : Word → Box (Y →ₗ[ℂ] ℂ)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (H : ℕ → Word → Both (X →ₗ[ℂ] ℂ))
    (h : ∀ n s, targetMap (H n s) = KSDg.full intoOne (KSDg.last b) x y n s) :
    (leg (join z b) y).comp (leg (incoming (coords b z)) x) =
      (lastMap z X).realizes 5 H :=
  binary (incoming (coords b z)) (join z b) (lastMap z X)
    intoOne (KSDg.last b) (fun _ => rfl) (joinValue z b) x y H a c
    (fun n s => congrArg LinearMap.toAddMonoidHom (h n s))

end
end KSSplice