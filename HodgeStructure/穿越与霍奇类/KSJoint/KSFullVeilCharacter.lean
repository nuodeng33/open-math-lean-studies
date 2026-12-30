import KSFullVeilJoint

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag

def extra (s t : Vertex) (w : Whole) : Net →+ ℂ :=
  AddMonoidHom.mk' (fun a => price false s (lhs w) (lhs a) - price true t (rhs w) (rhs a))
   (by
    intro a b
    rw [show lhs (a+b) = lhs a+lhs b from rfl,show rhs (a+b) = rhs a+rhs b from rfl,
       map_add,map_add,add_sub_add_comm])

def twist (s t : Vertex) (w : Whole) : Atlas.Multiplier Atlas.Eight where
  value a _ := Complex.exp (extra s t w a)
  nonzero a _ := Complex.exp_ne_zero _
  entire _ := contDiff_const
  zero _ := by rw [map_zero,Complex.exp_zero]
  product a b _ := by rw [map_add,Complex.exp_add]

theorem zeroDegree (s t : Vertex) (w : Whole) : KSHeight.flat (twist s t w) :=
  KSHeight.character _ (fun _ _ _ => rfl)

def original (a : Net) (x : Whole) :=
  stage false 0 (lhs a) (lhs x) - stage true 0 (rhs a) (rhs x)

theorem fullEquality (s t : Vertex) (w x : Whole) (a : Net)
    (p : (pair s t).admissible a) (h : (pair s t).onSupport w x) :
    extra s t w a + ∑ i, exponent s t a x i = original a x := by
  obtain ⟨h₁,h₂⟩ := (paired s t w x).mp h
  obtain ⟨p₁,p₂⟩ := (fullGrid s t a).mp p
  rw [separated]
  change price false s (lhs w) (lhs a) - price true t (rhs w) (rhs a) + _ = _
  rw [sub_add_sub_comm,exactShift false s _ _ _ p₁ h₁,exactShift true t _ _ _ p₂ h₂]
  rfl

theorem optical (s t : Vertex) (w x : Whole) (a : Net)
    (p : (pair s t).admissible a) (h : (pair s t).onSupport w x) :
    (twist s t w).value a x * ∏ i, Complex.exp (exponent s t a x i) =
      Complex.exp (original a x) := by
  rw [←fullEquality s t w x a p h,Complex.exp_add,Complex.exp_sum]
  rfl

end
end KSVeil