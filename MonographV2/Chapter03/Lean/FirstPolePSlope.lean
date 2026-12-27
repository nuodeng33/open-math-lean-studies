import FirstPoleDirection

/-! Evaluation of the two original high equations on the low locus.
Both the small and the unbounded chart for x are retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem high_inputs (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let τ := parameter K
    let v := view A τ V
    let k := view A τ W 2
    let p := view A τ P
    ∃ H J C E D : K,
      reads A H (v 3-v 5*k) ∧ reads A J (p 11) ∧ reads A C (v 4) ∧
      reads A E (p 11) ∧ reads A D (p 7) ∧
      E=w.x*H ∧ D=C*E-w.x*J := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  let v := view A τ V
  let k := view A τ W 2
  let p := view A τ P
  let H := hOf Y T/τ
  let J := (L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)/τ
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hs : 1 < A.valuation w.s := (displacements hc x ht h4 pole).1
  have sc := scaled_divisions hc x ht
  rw [oddScale_eq hc x ht h4 pole] at sc
  obtain ⟨_,_,v0,p0,w0,_,_⟩ := sc
  obtain ⟨hl,_,hg,hj,_,hf⟩ := exact_odd_columns hc x ht h4 pole
  have ll : reads A (W.coeff 1/τ) 0 := reads.tiny hs hl
  have bb : reads A (V.coeff 5/τ) (v 5) := reads.odd hn v0 (by decide)
  have aa : reads A (V.coeff 6) (v 6) := reads.even v0 (by decide)
  have kk : reads A (W.coeff 2) k := reads.even w0 (by decide)
  have cc : reads A (V.coeff 3/τ) (v 3) := reads.odd hn v0 (by decide)
  have ee : reads A (P.coeff 11/τ) (p 11) := reads.odd hn p0 (by decide)
  have hh : reads A H (v 3-v 5*k) := by
    have he : H=V.coeff 3/τ - V.coeff 6*(W.coeff 1/τ) -
        (V.coeff 5/τ)*W.coeff 2 + 2*W.coeff 2*(W.coeff 1/τ) := by
      unfold H hOf V W
      ring
    rw [he]
    simpa only [mul_zero,sub_zero,add_zero] using
      ((cc.sub (aa.mul ll)).sub (bb.mul kk)).add (kk.twice.mul ll)
  have jj : reads A J (p 11) := by
    have gg : reads A (w.g/τ) 0 := reads.tiny hs hg
    have ff : reads A w.f 0 := reads.of_lt hf
    have dd : reads A ((L.coeff 3-P.coeff 11)/τ) 0 := reads.tiny hs hj
    have he : J=P.coeff 11/τ+(L.coeff 3-P.coeff 11)/τ-
        W.coeff 2*(w.g/τ)-(W.coeff 1/τ)*w.f := by
      unfold J
      ring
    rw [he]
    simpa only [mul_zero,sub_zero,add_zero] using
      ((ee.add dd).sub (kk.mul gg)).sub (ll.mul ff)
  refine ⟨H,J,V.coeff 4,P.coeff 11/τ,P.coeff 7/τ,hh,jj,reads.even v0 (by decide),
    ee,reads.odd hn p0 (by decide),?_,?_⟩
  · rw [show P.coeff 11=w.x*hOf Y T from ok.P11,mul_div_assoc]
  have e7 := high_eq_seven hy w
  have z : (secS Y w).coeff 7=0 := congrFun (original_rows x.val) 0
  change (secS Y w).coeff 7=P.coeff 7+
    w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T at e7
  rw [z] at e7
  rw [show P.coeff 11=w.x*hOf Y T from ok.P11]
  unfold J
  linear_combination -τ⁻¹*e7

theorem two_high_cases (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let v := view A (parameter K) (vOf Y T)
    let k := view A (parameter K) (wOf Y T) 2
    let p := view A (parameter K) (pOf Y T)
    (A.valuation w.x≤1 → p 11=red A w.x*(v 3-v 5*k) ∧ p 7=v 4*p 11-red A w.x*p 11) ∧
    (1 < A.valuation w.x → v 3=v 5*k ∧ p 11=0) := by
  obtain ⟨H,J,C,E,D,hh,hj,cc,ee,dd,h1,h2⟩ := high_inputs hc x ht h4 pole
  constructor
  · intro hx
    have a := (reads.of_le hx).mul hh
    have b := (cc.mul ee).sub ((reads.of_le hx).mul hj)
    rw [←h1] at a
    rw [←h2] at b
    exact ⟨ee.2.symm.trans a.2,dd.2.symm.trans b.2⟩
  intro hx
  have hu := tiny_factor zero_lt_one hx (h1 ▸ ee.1 : A.valuation ((origInput x.val).x*H)≤1)
  have he := A.valuation.map_sub_le (Six.times_bounded A.valuation cc.1 ee.1) dd.1
  rw [h2,sub_sub_cancel] at he
  have hv := tiny_factor zero_lt_one hx he
  exact ⟨sub_eq_zero.mp (hh.2.symm.trans (reads.of_lt hu).2),
    hj.2.symm.trans (reads.of_lt hv).2⟩

#print axioms high_inputs
#print axioms two_high_cases
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
