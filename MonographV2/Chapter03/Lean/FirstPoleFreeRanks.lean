import FirstPoleAxisFactor
import FirstPoleTheta
import FirstPoleLimit

/-! In the bounded section at a constant pole, either upper pole
leaves at most three additional coordinates among V and L. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 25500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem three_high_at_zero [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hp : 1 < A.valuation (origInput x.val).c)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    (upper : 1 < A.valuation (origInput x.val).x ∨ 1 < A.valuation (origInput x.val).u)
    (d : K) :
    let Y := AffineB.F x.val
    let B := freeFactor x.val d
    let f := view A (parameter K)
    let v := f (vOf Y B)
    let k := f (wOf Y B)
    let l := f (lOf Y B)
    ∃ a b c : ResidueField A, ∀ D : IntermediateField ℚ (ResidueField A),
      k 1∈D → k 2∈D → a∈D → b∈D → c∈D →
      v 3∈D ∧ v 5∈D ∧ v 6∈D ∧ l 3∈D ∧ l 5∈D ∧ l 6∈D := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let τ := parameter K
  let f := view A τ
  let v := f (vOf Y T)
  let k := f (wOf Y T)
  let l := f (lOf Y T)
  let p := f (pOf Y T)
  have hn := parameter_ne K
  obtain ⟨hd,hr⟩ := max_le_iff.mp hu
  have aux : ∃ a b c : ResidueField A, ∀ D : IntermediateField ℚ (ResidueField A),
      k 1∈D → k 2∈D → a∈D → b∈D → c∈D →
      v 3∈D ∧ v 5∈D ∧ v 6∈D ∧ l 3∈D ∧ l 5∈D ∧ l 6∈D := by
    rcases lt_or_ge 1 (A.valuation w.x) with hx|hx
    · obtain ⟨u,j⟩ := high_at_pole hc x ht hx hn hd
      obtain ⟨a,b,c,h⟩ := pole_three_scalars v k l p u j
        (rank_at_pole hc x ht h4 hx hn hd hr)
      refine ⟨a,b,c,?_⟩
      intro D h1 h2 ha hb hc
      obtain ⟨v3,v5,v6,l3,l5,l6,_⟩ := h D h1 h2 ha hb hc
      exact ⟨v3,v5,v6,l3,l5,l6⟩
    have high := upper.resolve_left (not_lt.mpr hx)
    obtain ⟨h3,h5,h6⟩ := vertical_limits hc x ht h4 hx high hd hr
    have l5 : l 5=0 := view_vanish hn h5 (by decide)
    have l6 : l 6=0 := by
      change layer A τ 6 _=0
      rw [layer_even _ _ (by decide)]
      exact (red_vanish h6.le).mpr h6
    have l3 : l 3=p 11 := by
      have r := scaled_divisions hc x ht
      obtain ⟨_,_,_,p0,_,l0,_⟩ := r
      have a := stretch_grade hd l0
      have b : (parityGrade A.valuation (A.valuation τ)).pure 3 ((pOf Y T).coeff 11) :=
        (parityGrade A.valuation (A.valuation τ)).period (i:=11) (by decide)
          (stretch_grade hd p0 11)
      have z := (layer_sub hn (a 3) b).symm.trans (view_vanish hn h3 (by decide))
      exact sub_eq_zero.mp z
    have ht : p 11=0 := invisible_top hc x ht h4 hp hu
    refine ⟨v 3,v 5,v 6,?_⟩
    intro D _ _ a b c
    rw [l3,ht,l5,l6]
    exact ⟨a,b,c,D.zero_mem,D.zero_mem,D.zero_mem⟩
  let B := freeFactor x.val d
  obtain ⟨a,b,c,h⟩ := aux
  refine ⟨a,b,c,?_⟩
  intro D ha hb a' b' c'
  have e : wOf Y B=wOf Y T := (free_difference x.val d).2.1
  have a1 : f (wOf Y B) 1=k 1 := congrArg (fun R => f R 1) e
  have a2 : f (wOf Y B) 2=k 2 := congrArg (fun R => f R 2) e
  change f (wOf Y B) 1∈D at ha
  change f (wOf Y B) 2∈D at hb
  rw [a1] at ha
  rw [a2] at hb
  obtain ⟨v0,l0,_⟩ := free_upper_entries x.val d
  have ve (j : ℕ) (hj : 0 < j) : f (vOf Y B) j=v j :=
    congrArg (layer A τ j) (v0 j hj)
  have le (j : ℕ) (hj : 4 < j ∨ j=3) : f (lOf Y B) j=l j :=
    congrArg (layer A τ j) (l0 j hj)
  change f (vOf Y B) 3∈D ∧ f (vOf Y B) 5∈D ∧ f (vOf Y B) 6∈D ∧
    f (lOf Y B) 3∈D ∧ f (lOf Y B) 5∈D ∧ f (lOf Y B) 6∈D
  rw [ve 3 (by decide),ve 5 (by decide),ve 6 (by decide),le 3 (by decide),
    le 5 (by decide),le 6 (by decide)]
  exact h D ha hb a' b' c'

#print axioms three_high_at_zero
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
