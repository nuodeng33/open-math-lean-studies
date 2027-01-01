import PrismRows

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

/-- Adjacent Hurwitz move on crossed-homomorphism values at (x,y) with y negative. -/
def over (i : I) (v b : V) : V × V := (b,-(v + (g i b-b)))

/-- Adjacent move on the next pair (y,x) with y negative. -/
def back (i : I) (b v : V) : V × V := (v,(g i).symm (b + (-v-v)))

omit [LinearOrder I] in
theorem adjacent (i : I) (v : V) :
    back g i (over g i v 0).1 (over g i v 0).2 =
      (-v, (g i).symm v + (g i).symm v) := by
  simp [back,over,sub_eq_add_neg]

/-- Return displaced point to the right and remove the indicated coboundary. -/
def returnTrip (i : I) (v : I → V) (atPair : V × V) (j : I) : V :=
  (if i = j then atPair.1 else
    if i < j then (atPair.2 - g j atPair.2) - (-v j)
    else v j) - (hit g i v - g j (hit g i v))

theorem braid_value (i : I) (v : I → V) :
    returnTrip g i v (back g i (over g i (v i) 0).1 (over g i (v i) 0).2) =
      move g i v := by
  rw [adjacent]
  funext j
  change returnTrip g i v (-v i, hit g i v + hit g i v) j = _
  simp only [returnTrip,move,Pi.add_apply,row,map_add]
  by_cases e : i = j
  · subst j
    have he : g i (hit g i v) = v i := LinearEquiv.apply_symm_apply _ _
    simp only [ite_true,he]
    abel
  · simp only [e,ite_false]
    split <;> abel

end Prism
