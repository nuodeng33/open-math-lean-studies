import FirstPoleHiddenShared
import FirstPoleRatioOnly
import FirstPoleSlopeRank
import FirstPoleVisibleRank

/-! After the three-slot contradiction the scaled quartic
coefficient has a pole and dominates the scaled constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem ratio_dominant_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) (hz : (freeFactor x.val d).coeff 0=0)
    (high : 1 < A.valuation (((origInput x.val).c-d)*beta x.val))
    (large : A.valuation (((origInput x.val).c-d)*(origInput x.val).x) <
       A.valuation (((origInput x.val).c-d)*beta x.val)) : False := by
  let w := origInput x.val
  let T := freeFactor x.val d
  let Y := AffineB.F x.val
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let U := wbar V W
  let R := Y%ₘT
  let B := AffineB.octic x.val
  let c := w.c-d
  let τ := parameter K
  let g := parityGrade A.valuation (A.valuation τ)
  have hx : A.valuation w.x<1 := by
    apply lt_of_lt_of_le _ (finite_beta hc x ht h4 hu)
    by_contra! l
    rw [map_mul,map_mul] at large
    exact (not_le.mpr large) (mul_le_mul_of_nonneg_left l zero_le)
  have t : Centered T 12 := freeFactor_center x.val d
  have hb : Centered B 8 := AffineB.octic_top x.val
  have hw : Centered W 4 := w_top (AffineB.F_top _) t
  have hl : L.natDegree≤6 := (free_upper_entries x.val d).2.2
  have ht' : T=L+V*W := (modByMonic_add_div _ _).symm
  have hv : V-B=C w.x*U+C (beta x.val) := free_octic x.val d
  have low : lowSpace ((R+T*(C (c*w.x)*U+C (c*beta x.val)))%ₘB) :=
    actual_scaled_rows x.val d
  obtain ⟨b,u,t0,m,r⟩ := graded_octic hc x ht h4 hu hd
  have good {F : K[X]} (h : g.Good F) : g.Good (F%ₘB) :=
    (g.good_div_mod _ _ h b hb.monic (by rw [hb.degree])).2
  have hn : τ≠0 := parameter_ne K
  apply three_free_vanish hc x ht h4 hp hu hd hz
  intro i hi
  have z := dominant_transform hb hw hl ht' hv low i hi
  have bound := dominant_small z high large hx
    (rescale_le hn (good r i)) (rescale_le hn (good (g.good_mul t0 u) i))
    (rescale_le hn (good (g.good_mul u m) i))
  exact (reads.of_lt bound).2

theorem visible_ratio_bounds (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) (hz : (freeFactor x.val d).coeff 0=0)
    (hi : 1 < A.valuation ((origInput x.val).c-d)) :
    let w := origInput x.val
    let a := (w.c-d)*w.x
    let b := (w.c-d)*beta x.val
    1 < A.valuation a ∧ A.valuation b ≤ A.valuation a := by
  intro w a b
  rcases lt_or_ge 1 (A.valuation b) with h|h
  · have le : A.valuation b ≤ A.valuation a :=
      le_of_not_gt (ratio_dominant_impossible hc x ht h4 hp hu hd hz h)
    exact ⟨h.trans_le le,le⟩
  have pole : 1 < A.valuation a := lt_of_not_ge
    (fun ha => bounded_rescaled_impossible hc x ht h4 hp hu hd hz hi ha h)
  exact ⟨pole,h.trans pole.le⟩

#print axioms ratio_dominant_impossible
#print axioms visible_ratio_bounds
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
