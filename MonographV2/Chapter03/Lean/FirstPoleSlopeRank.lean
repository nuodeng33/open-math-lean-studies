import FirstPoleTraceCut
import FirstPoleAxisFactor

/-! In the zero-constant representative, losing the three free
slots of L is incompatible with independence of the labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem three_free_vanish (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) (hz : (freeFactor x.val d).coeff 0=0)
    (missing : ∀ i, i=3 ∨ i=5 ∨ i=6 →
       view A (parameter K) (lOf (AffineB.F x.val) (freeFactor x.val d)) i=0) : False := by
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
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 2,f V 3,f V 4,f V 5,f V 6,f W 0,f W 1,f W 2,f L 1,f L 2,f L 4,
      f P 0,f P 1,f P 2,f P 4,f P 8,f R 0,f R 1,f R 2,f R 3,f R 4,f R 5,
      f R 6,f R 7,f R 8,f R 9,f R 10,f R 11]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have tv : tracked A τ D V := by
    refine tracked_centered (n:=6) (v_top hy t) (by decide) v0 ?_
    intro j hj
    interval_cases j
    · exact all 0
    · exact all 1
    · exact all 2
    · exact all 3
    · exact all 4
    · exact all 5
    · exact all 6
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) (w_top hy t) (by decide) w0 ?_
    intro j hj
    interval_cases j
    · exact all 7
    · exact all 8
    · exact all 9
  have tl : tracked A τ D L := by
    refine tracked_zero_lower hn hc.small hT hz hl tv tw l0 ?_
    intro j lo hi
    interval_cases j
    · exact all 10
    · exact all 11
    · rw [missing 3 (by decide)]
      exact D.zero_mem
    · exact all 12
    · rw [missing 5 (by decide)]
      exact D.zero_mem
    · rw [missing 6 (by decide)]
      exact D.zero_mem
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
    have n : R.natDegree≤11 := Nat.le_of_lt_succ (rem_bound t.monic t.degree (by decide))
    apply tracked_degree n r0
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

#print axioms three_free_vanish
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
