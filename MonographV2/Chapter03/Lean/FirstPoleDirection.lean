import FirstPoleLeading
import FirstPoleUnitScale
import SecondOriginalHighQuadratic

/-! The first odd coefficient of V is read from the independent
coefficient in degree 29. The leading cubic terms can therefore be
evaluated even when the coefficient of the actual shift is unbounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}

namespace reads
variable {τ : K} {P : K[X]} {i : ℕ}
theorem even (p : (parityGrade A.valuation (A.valuation τ)).Good P) (hi : i%2=0) :
    reads A (P.coeff i) (view A τ P i) := by
  rw [view,layer_even _ _ hi]
  exact of_le (p i).1

theorem odd (hn : τ≠0) (p : (parityGrade A.valuation (A.valuation τ)).Good P) (hi : i%2=1) :
    reads A (P.coeff i/τ) (view A τ P i) := by
  have h := at_grade hn p i
  rw [hi,pow_one] at h
  exact h

theorem tiny {s u : K} (hs : 1 < A.valuation s) (h : A.valuation (s*u/τ)≤1) :
    reads A (u/τ) 0 := by
  rw [mul_div_assoc] at h
  exact of_lt (tiny_factor zero_lt_one hs h)
end reads

variable [CharZero K] [Algebra PencilField K]

theorem actual_directions (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let R := shiftR3 (Y/ₘT) V U
    let τ := parameter K
    let v := view A τ V
    let k := view A τ W 2
    reads A (U.coeff 2) (v 6-k) ∧ reads A (U.coeff 1/τ) (v 5) ∧
    reads A (R.coeff 6) (v 6-2*k) ∧ reads A (R.coeff 5/τ) (v 5) ∧
    reads A (R.coeff 3/τ) (2*(v 6-k)*v 5-v 3) ∧
    reads A (Y.coeff 29/τ) (3*v 5) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let τ := parameter K
  let R := shiftR3 Q V U
  let v := view A τ V
  let k := view A τ W 2
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hs : 1 < A.valuation w.s := (displacements hc x ht h4 pole).1
  have sc := scaled_divisions hc x ht
  rw [oddScale_eq hc x ht h4 pole] at sc
  obtain ⟨_,_,v0,_,w0,_,_⟩ := sc
  have ll : reads A (W.coeff 1/τ) 0 :=
    reads.tiny hs (exact_odd_columns hc x ht h4 pole).1
  have bb : reads A (V.coeff 5/τ) (v 5) := reads.odd hn v0 (by decide)
  have aa : reads A (V.coeff 6) (v 6) := reads.even v0 (by decide)
  have kk : reads A (W.coeff 2) k := reads.even w0 (by decide)
  have cc : reads A (V.coeff 3/τ) (v 3) := reads.odd hn v0 (by decide)
  obtain ⟨r6,r5,r3,u2,u1,y29⟩ := top_three hy ok.cent
  change U.coeff 2=V.coeff 6-W.coeff 2 at u2
  change U.coeff 1=V.coeff 5-W.coeff 1 at u1
  change R.coeff 6=V.coeff 6-2*W.coeff 2 at r6
  change R.coeff 5=V.coeff 5-2*W.coeff 1 at r5
  change R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at r3
  change Y.coeff 29=3*V.coeff 5+2*W.coeff 1 at y29
  have ku : reads A (U.coeff 2) (v 6-k) := u2.symm ▸ aa.sub kk
  have bu : reads A (U.coeff 1/τ) (v 5) := by
    rw [u1,sub_div]
    simpa only [sub_zero] using bb.sub ll
  refine ⟨ku,bu,?_,?_,?_,?_⟩
  · exact r6.symm ▸ aa.sub kk.twice
  · change reads A (R.coeff 5/τ) (v 5)
    rw [r5,sub_div,mul_div_assoc]
    simpa only [mul_zero,sub_zero] using bb.sub ll.twice
  · change reads A (R.coeff 3/τ) (2*(v 6-k)*v 5-v 3)
    rw [r3,show (2*U.coeff 1*U.coeff 2-V.coeff 3)/τ =
          2*U.coeff 2*(U.coeff 1/τ)-V.coeff 3/τ by ring]
    exact (ku.twice.mul bu).sub cc
  change reads A (Y.coeff 29/τ) (3*v 5)
  rw [y29,show (3*V.coeff 5+2*W.coeff 1)/τ =
    2*(V.coeff 5/τ)+V.coeff 5/τ+2*(W.coeff 1/τ) by ring,
    show 3*v 5=2*v 5+v 5+2*0 by ring]
  exact (bb.twice.add bb).add ll.twice

theorem odd_nonzero [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    view A (parameter K) (secV (AffineB.F x.val) (origInput x.val)) 5 ≠ 0 := by
  obtain ⟨_,_,_,_,_,y⟩ := actual_directions hc x ht h4 pole
  have u := y.2
  have q := target_readout A x 29
  change layer A (parameter K) 29 ((AffineB.F x.val).coeff 29)=red A (constants K 29) at q
  rw [layer_odd _ _ (by decide)] at q
  intro hh
  change view A (parameter K) (vOf (AffineB.F x.val)
    (sectionT (AffineB.F x.val) (origInput x.val))) 5=0 at hh
  apply (residual_labels hc).ne_zero 29
  exact q.symm.trans (u.trans (by rw [hh,mul_zero]))

#print axioms actual_directions
#print axioms odd_nonzero
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
