import KSFullPinPiece

namespace KSPin
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

def repr (x : piece p S A i) : V → M := Classical.choose (present x)
theorem asRepr (x : piece p S A i) : ∃ h : defined p S A i (repr x), mk h=x :=
  Classical.choose_spec (present x)
theorem valid (x : piece p S A i) : defined p S A i (repr x) := (asRepr x).choose
theorem useRepr (x : piece p S A i) : mk (valid x)=x := (asRepr x).choose_spec

theorem same {f : V → M} (h : defined p S A i f) : repr (mk h) =ᶠ[𝓝 p] f :=
  eq.mp (useRepr (mk h))

def value (x : piece p S A i) : M := repr x p

theorem valMk {f : V → M} (h : defined p S A i f) : value (mk h) = f p :=
  (same h).self_of_nhds

theorem valConst (x : A i) : value (constant p S x) = x.val := valMk _

theorem valZero : value (0 : piece p S A i) = 0 := valConst (0:A i)

theorem valAdd (x y : piece p S A i) : value (x+y) = value x + value y := by
  obtain ⟨_,h,rfl⟩ := present x
  obtain ⟨_,t,rfl⟩ := present y
  rw [←added,valMk,valMk,valMk]
  rfl

theorem valScale (r : R p) (x : piece p S A i) :
    value (r • x) = evaluate p r • value x := by
  obtain ⟨_,h,rfl⟩ := presents r
  obtain ⟨g,t,rfl⟩ := present x
  rw [←scaled,valMk,valMk]
  exact congrArg (fun c : ℂ => c • g p) (valueOf h).symm

theorem valNeg (x : piece p S A i) : value (-x) = -value x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←valAdd,neg_add_cancel,valZero]

def atPoint (p : V) (S : Model M) (A : Weight M) (i : ℤ) :
    piece p S A i →ₛₗ[evaluate p] A i where
  toFun x := ⟨value x,(valid x).atPt.1⟩
  map_add' x y := Subtype.ext (valAdd x y)
  map_smul' r x := Subtype.ext (valScale r x)

theorem constantPoint (x : A i) : atPoint p S A i (constant p S x) = x :=
  Subtype.ext (valConst x)

end
end KSPin