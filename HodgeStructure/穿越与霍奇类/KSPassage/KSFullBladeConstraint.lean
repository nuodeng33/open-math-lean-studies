import KSFullBladeBasis
import Mathlib.Algebra.Category.ModuleCat.Projective

namespace KSBlade
open Filter Topology KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {I : Type}

variable (L : piece p (simple M) A i →ₗ[R p] piece p T B j)

theorem rule (x : piece p (simple M) A i) :
    value (L x)=value (L (constant p (simple M) (atPoint p (simple M) A i x))) := by
  have h : x ∈ Submodule.span (R p)
      (Set.range (fun y : A i => constant p (simple M) y)) := generated x
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨y,rfl⟩ := e
    rw [constantPoint]
  | zero =>
    rw [map_zero,map_zero,constZero,map_zero]
  | add x y _ _ a b =>
    rw [map_add,map_add,constAdd,map_add,valAdd,valAdd,a,b]
  | smul r x _ t =>
    rw [map_smul,map_smulₛₗ,constScale,map_smul,valScale,valScale,evaluateConst,t]

theorem erases (x : piece p (simple M) A i) (h : value x=0) :
    value (L x)=0 := by
  have q : atPoint p (simple M) A i x=0 := Subtype.ext h
  rw [rule L x,q,constZero,map_zero,valZero]

def chosen (p : V) (A : Weight M) (i : ℤ) :
    Module.Basis (Module.Free.ChooseBasisIndex ℂ (A i)) (R p) (piece p (simple M) A i) :=
  basis (Module.Free.chooseBasis ℂ (A i)) p

theorem projective (p : V) (A : Weight M) (i : ℤ) :
    Module.Projective (R p) (piece p (simple M) A i) :=
  Module.Projective.of_basis (chosen p A i)

end
end KSBlade