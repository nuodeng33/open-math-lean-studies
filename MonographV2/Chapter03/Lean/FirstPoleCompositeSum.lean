import FirstPoleMidBlocks
import FirstPoleUpperCommon
import FirstPoleRatioUpper

/-! In the remaining chart the shifted quartic reads three lower
entries, and one of the two candidate generators always suffices.
Keep both low displacements and all twelve entries of R. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem quartic_dominant_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) (hz : (freeFactor x.val d).coeff 0=0)
    (ha : 1 < A.valuation (((origInput x.val).c-d)*(origInput x.val).x))
    (hb : A.valuation (((origInput x.val).c-d)*beta x.val) ≤
      A.valuation (((origInput x.val).c-d)*(origInput x.val).x)) : False := by
  classical
  let : CharZero (ResidueField A) := residual_charZero hc
  let T := freeFactor x.val d
  let Y := AffineB.F x.val
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := Y%ₘT
  let τ := parameter K
  let f := view A τ
  have hn : τ≠0 := parameter_ne K
  have eq : A.valuation τ=freeScale A.valuation x :=
    le_antisymm (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hu
  have hy : Centered Y 32 := AffineB.F_top _
  have t : Centered T 12 := freeFactor_center _ _
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hl : L.natDegree≤6 := (free_upper_entries x.val d).2.2
  obtain ⟨_,_,v0,w0,l0,p0,r0⟩ := freeFactor_grades hc x ht h4 hd eq
  let w := origInput x.val
  let B := AffineB.octic x.val
  let a := (w.c-d)*w.x
  let b := (w.c-d)*beta x.val/a
  let G := shiftPair V W b
  let Q := adjustL W L B G w.x
  let last := if f Q 5=0 then f V 2 else f Q 5
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 4,f V 5,f V 6,f W 0,f W 1,f W 2,red A w.x,red A b,
      f Q 6,f Q 4,last,f P 0,f P 1,f P 2,f P 4,f P 8,f R 0,f R 1,f R 2,
      f R 3,f R 4,f R 5,f R 6,f R 7,f R 8,f R 9,f R 10,f R 11]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have ap : 0<A.valuation a := zero_lt_one.trans ha
  have an : a≠0 := A.valuation.ne_zero_iff.mp ap.ne'
  have inv : A.valuation a⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  have x0 : known A τ D 0 w.x := by
    refine ⟨⟨(visible_upper hc x ht h4 hu).1,fun j => False.elim (by omega)⟩,?_⟩
    rw [layer_even _ _ (by decide)]
    exact all 8
  have b0 : known A τ D 0 b := by
    have le : A.valuation b≤1 := by
      unfold b
      rw [map_div₀]
      exact (div_le_one₀ ap).mpr hb
    refine ⟨⟨le,fun j => False.elim (by omega)⟩,?_⟩
    rw [layer_even _ _ (by decide)]
    exact all 9
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) (w_top hy t) (by decide) w0 ?_
    intro j hj
    interval_cases j
    · exact all 5
    · exact all 6
    · exact all 7
  have choice : last∈D := all 12
  have q5 : f Q 5∈D := by
    by_cases em : f Q 5=0
    · rw [em];exact D.zero_mem
    simpa only [last,ite_eq_right em] using choice
  have extra (em : f Q 5=0) : f V 2∈D := by
    simpa only [last,ite_eq_left em] using choice
  have hr : R.natDegree≤11 := Nat.le_of_lt_succ (rem_bound t.monic t.degree (by decide))
  obtain ⟨hB,hQ,low⟩ := large_reduction x.val d an
  have o := (graded_octic hc x ht h4 hu hd).1
  have third := third_slot_at_product hn x.val d ha v0 w0 r0
  obtain ⟨tv,tl⟩ := read_middle_pair hn hc.small x0 b0 inv (v_top hy t)
    (AffineB.octic_top _) hl hr hT hz v0 tw o r0 l0 (all 0) (all 1) (all 2)
    (all 3) (all 4) third hB hQ low (all 10) (all 11) q5 extra
  have tp : tracked A τ D P := by
    refine tracked_projection (quiet_projected hc x ht h4 hp hu hd) tv p0 ?_
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact all 13
    · exact all 14
    · exact all 15
    · exact all 16
    · exact all 17
  have tr : tracked A τ D R := by
    apply tracked_degree hr r0
    intro j hj
    interval_cases j
    · exact all 18
    · exact all 19
    · exact all 20
    · exact all 21
    · exact all 22
    · exact all 23
    · exact all 24
    · exact all 25
    · exact all 26
    · exact all 27
    · exact all 28
    · exact all 29
  apply too_few hc x z (by decide)
  exact tracked.eval_rows hn hc.small hT (v_decompose _ _) tv tw tl tp tr

#print axioms quartic_dominant_impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
