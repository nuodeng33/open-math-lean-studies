import FirstPoleFinite
import SecondOriginalHighQuadratic

/-! Restrictions from the two highest odd equations at a pole of x.
The odd scale may be larger than the target parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem high_at_pole (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (hx : 1 < A.valuation (origInput x.val).x)
    {ω : K} (hn : ω≠0) (hd : oddScale A.valuation x ≤ A.valuation ω) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    let l := view A ω (lOf Y T)
    v 3 = v 6*k 1 + v 5*k 2 - 2*k 2*k 1 ∧
    l 3 = k 2*l 5 + k 1*l 6 := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let v := view A ω V
  let k := view A ω W
  let l := view A ω L
  let p := view A ω P
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨_,_,v0,p0,w0,l0,_⟩ := scaled_divisions hc x ht
  have v1 := stretch_grade hd v0
  have p1 := stretch_grade hd p0
  have w1 := stretch_grade hd w0
  have l1 := stretch_grade hd l0
  have a : reads A (V.coeff 6) (v 6) := reads.even v1 (by decide)
  have b : reads A (V.coeff 5/ω) (v 5) := reads.odd hn v1 (by decide)
  have c : reads A (V.coeff 3/ω) (v 3) := reads.odd hn v1 (by decide)
  have h : reads A (W.coeff 2) (k 2) := reads.even w1 (by decide)
  have m : reads A (W.coeff 1/ω) (k 1) := reads.odd hn w1 (by decide)
  have f : reads A (L.coeff 6) (l 6) := reads.even l1 (by decide)
  have r : reads A (L.coeff 5/ω) (l 5) := reads.odd hn l1 (by decide)
  have z : reads A (L.coeff 3/ω) (l 3) := reads.odd hn l1 (by decide)
  have e : reads A (P.coeff 11/ω) (p 11) := reads.odd hn p1 (by decide)

  let H := hOf Y T/ω
  let J := (L.coeff 3 - W.coeff 2*L.coeff 5 - W.coeff 1*L.coeff 6)/ω
  have hh : reads A H (v 3-v 6*k 1-v 5*k 2+2*k 2*k 1) := by
    rw [show H=V.coeff 3/ω-V.coeff 6*(W.coeff 1/ω)-
         V.coeff 5/ω*W.coeff 2+2*W.coeff 2*(W.coeff 1/ω) by
         unfold H hOf V W
         ring]
    exact ((c.sub (a.mul m)).sub (b.mul h)).add (h.twice.mul m)
  have jj : reads A J (l 3-k 2*l 5-k 1*l 6) := by
    rw [show J=L.coeff 3/ω-W.coeff 2*(L.coeff 5/ω)-
        W.coeff 1/ω*L.coeff 6 by unfold J; ring]
    exact (z.sub (h.mul r)).sub (m.mul f)
  have d : reads A (P.coeff 7/ω) (p 7) := reads.odd hn p1 (by decide)
  have g : reads A (V.coeff 4) (v 4) := reads.even v1 (by decide)
  have hH : P.coeff 11/ω=w.x*H := by
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,mul_div_assoc]
  have hJ : V.coeff 4*(P.coeff 11/ω)-P.coeff 7/ω=w.x*J := by
    have eq := high_eq_seven hy w
    have hz : (secS Y w).coeff 7=0 := congrFun (original_rows x.val) 0
    change (secS Y w).coeff 7=P.coeff 7+
      w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T at eq
    rw [hz] at eq
    unfold J
    rw [show L.coeff 5=w.g from ok.L5,show L.coeff 6=w.f from ok.L6,
      show P.coeff 11=w.x*hOf Y T from ok.P11]
    linear_combination ω⁻¹*eq
  have small (y : K) (hy : A.valuation (w.x*y)≤1) : red A y=0 :=
    (reads.of_lt (tiny_factor zero_lt_one hx hy)).2
  have sh := hh.2.symm.trans (small H (by rw [←hH]; exact e.1))
  have sj := jj.2.symm.trans (small J (by rw [←hJ];exact ((g.mul e).sub d).1))
  change v 3=v 6*k 1+v 5*k 2-2*k 2*k 1 ∧ l 3=k 2*l 5+k 1*l 6
  constructor
  · linear_combination sh
  linear_combination sj

#print axioms high_at_pole
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
