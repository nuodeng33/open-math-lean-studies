import FirstPoleAxisRealized
import FirstPoleAxisSlope
import FirstPoleRatioOnly

/-! When the scaled constant is strictly larger than the scaled slope, three entries of the lower remainder vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}
    {x : AffineB.Fiber (target K dst₁)} {c ω : K} {z : Tangent.Axis (ResidueField A)}

namespace Tangent.Link
variable (a : Link A x c ω z)


include a in
theorem constant_dominates (hu : A.valuation (origInput x.val).u≤1)
    (high : 1 < A.valuation (((origInput x.val).c-c)*beta x.val))
    (large : A.valuation (((origInput x.val).c-c)*(origInput x.val).x) <
       A.valuation (((origInput x.val).c-c)*beta x.val)) : z.Dominant := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := freeFactor x.val c
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let R := Y%ₘT
  let B := AffineB.octic x.val
  let δ := w.c-c
  let α := δ*w.x
  let p := δ*beta x.val
  let g := parityGrade A.valuation (A.valuation ω)
  obtain ⟨t,y,v,r,_,_,s⟩ := freeFactor_grades a.hc x a.ht a.h4 a.hd a.he
  have u : g.Good (wbar V W) :=
    (graded_four g (AffineB.F_top _) (freeFactor_center _ _) y t v r).2.2.2.2
  let U := wbar V W
  have two : A.valuation 2=1 := by simpa using a.hc.integer_unit 2 (by decide)
  have hβ : A.valuation (beta x.val)≤1 :=
    A.valuation.map_sub_le hu (Six.times_bounded A.valuation two.le a.h4)
  have hx : A.valuation w.x<1 := by
    apply lt_of_lt_of_le _ hβ
    by_contra! h
    rw [map_mul,map_mul] at large
    exact (not_le.mpr large) (mul_le_mul_of_nonneg_left h zero_le)
  have hb : Centered B 8 := AffineB.octic_top x.val
  have hw : Centered W 4 := w_top (AffineB.F_top _) (freeFactor_center _ _)
  have hl : L.natDegree≤6 := (free_upper_entries x.val c).2.2
  have ht : T=L+V*W := (modByMonic_add_div _ _).symm
  have hv : V-B=C w.x*U+C (beta x.val) := free_octic x.val c
  have low : lowSpace ((R+T*(C α*U+C p))%ₘB) := actual_scaled_rows x.val c
  have gx : g.pure 0 w.x := ⟨hx.le,fun i => False.elim (by omega)⟩
  have gp : g.pure 0 (beta x.val) := ⟨hβ,fun i => False.elim (by omega)⟩
  have b : g.Good B := by
    have e : g.Good (V-(C w.x*U+C (beta x.val))) :=
      g.good_sub v (g.good_add (g.good_mul (g.constant gx) u) (g.constant gp))
    rwa [←hv,sub_sub_cancel] at e
  have good {F : K[X]} (h : g.Good F) : g.Good (F%ₘB) :=
    (g.good_div_mod _ _ h b hb.monic (by rw [hb.degree])).2
  have vanish (i : ℕ) (hi : i=3 ∨ i=5 ∨ i=6) : view A ω L i=0 := by
    have eq := dominant_transform hb hw hl ht hv low i hi
    have bd := dominant_small eq high large hx
      (rescale_le a.hn (good s i)) (rescale_le a.hn (good (g.good_mul t u) i))
      (rescale_le a.hn (good (g.good_mul u r) i))
    exact (reads.of_lt bd).2
  left
  rw [a.l,a.h,shadow_coeff,shadow_coeff,shadow_coeff]
  exact ⟨vanish 6 (by decide),vanish 5 (by decide),vanish 3 (by decide)⟩

#print axioms constant_dominates
end Tangent.Link
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
