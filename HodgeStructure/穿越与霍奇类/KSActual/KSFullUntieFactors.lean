import KSFullPhysicalUniversal

namespace KSUntie
open KSOuter KSSeed KSVeil
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag (lhs rhs)
open Atlas (Multiplier)
open KSDeck (planeMap V)
open KSTurning (pull)
open KSCarrier (Arrows)
open KSPhysical (Effective)
open KSLocal (Reflection)

/-- Inclusion of either block of four rows into the full eight rows. -/
def block {A : Type} [Zero A] (b : Bool) (x : Four → A) : Atlas.Eight → A :=
  if b then Sum.elim 0 x else Sum.elim x 0

theorem zero {A : Type} [Zero A] (b : Bool) : block b (0 : Four → A)=0 := by
  funext i
  cases b <;> cases i <;> rfl

theorem add {A : Type} [AddCommGroup A] (b : Bool) (x y : Four → A) :
    block b (x+y)=block b x+block b y := by
  funext i
  cases b <;> cases i <;> simp [block]

theorem lattice (b : Bool) (a : Grid) :
    block b (embed a)=embed (block b a) := by
  funext i
  cases b <;> cases i <;> simp [block,embed,KSSeed.displacement] <;> rfl

theorem entire (b : Bool) : ContDiff ℂ ω (block (A:=Pair) b) := by
  apply contDiff_pi.mpr
  intro i
  cases b <;> cases i <;> simp only [block,ite_true,Bool.false_eq_true,ite_false,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply] <;> fun_prop

def separate (b : Bool) : Multiplier Four where
  value a x := multiplier.value (block b a) (block b x)
  nonzero _ _ := multiplier.nonzero _ _
  zero x := by rw [zero,multiplier.zero]
  product a c x := by rw [add,multiplier.product,add,lattice]
  entire a := (multiplier.entire _).comp (entire b)

end
end KSUntie