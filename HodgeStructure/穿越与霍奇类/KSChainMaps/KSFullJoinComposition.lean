import KSFullJoinMaps

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSSingle (coords)
open KSShift (plain two)
open KSImplement (incoming outgoing)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

open KSOperator (fromOne intoOne choose)
open KSShift (source)

theorem firstCase {x : Word → Box X} {y : Word → Box (X →ₗ[ℂ] Y)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (S : ℕ → Word → Both Y)
    (h : ∀ n s, sourceMap (R:=ℂ) (S n s) =
      KSDg.full (KSDg.first (R:=ℂ) b) fromOne x y n s) :
    early z b x y S :=
  ⟨KSSplice.closed _ a,KSSplice.closed _ c,KSSplice.initial z b a c S h⟩

theorem lastCase {x : Word → Box (X →ₗ[ℂ] Y)} {y : Word → Box (Y →ₗ[ℂ] ℂ)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (S : ℕ → Word → Both (X →ₗ[ℂ] ℂ))
    (h : ∀ n s, targetMap (S n s) = KSDg.full intoOne (KSDg.last b) x y n s) :
    late z b x y S :=
  ⟨KSSplice.closed _ a,KSSplice.closed _ c,KSSplice.terminal z b a c S h⟩

theorem middleCase {x : Word → Box (X →ₗ[ℂ] Y)} {y : Word → Box (Y →ₗ[ℂ] Z)}
    (a : source (coords b z) x) (c : source (coords (!b) z) y)
    (S : ℕ → Word → Both (X →ₗ[ℂ] Z))
    (h : ∀ n s, middleMap (choose b (S n s)) = KSDg.full fromOne intoOne x y n s) :
    middle z b x y S :=
  ⟨KSSplice.closed _ a,KSSplice.closed _ c,KSSplice.through z b a c S h⟩

end
end KSJoin