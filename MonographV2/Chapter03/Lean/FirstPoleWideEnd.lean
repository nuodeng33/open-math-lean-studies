import FirstPoleWideMixedA
import FirstPoleWideView
import FirstPoleWideHigh
import FirstPoleWideRank

/-! The quadratic and linear shifts are bounded by the quartic parameter in the actual first pencil. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem shift_bound (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t) :
    let w := origInput x.val
    size A.valuation w.s w.r ≤ A.valuation w.t := by
  intro w
  apply le_of_not_gt
  intro fast
  let : CharZero (ResidueField A) := residual_charZero hc
  let τ := parameter K
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have hn : τ≠0 := parameter_ne K
  have up := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy ok.cent
  have hw : Centered W 4 := w_top hy ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have sc := odd_target hc x ht pole fast
  have a : Integral A.valuation (oddScale A.valuation x) T V W L P (Y%ₘT) :=
    bounded_section hc x ht
  obtain ⟨hs,_,hC,wl,hh,_⟩ := larger_shift hc x ht pole fast
  obtain ⟨_,hx,_,h0⟩ := tilt_pivot hc x ht pole fast
  obtain ⟨p11,p7,p5⟩ := zero_upper hc x ht sc hx h0
  obtain ⟨hg,hj⟩ := small_actual hc x ht pole fast
  obtain ⟨hu,hf,_⟩ := sixth hc x ht pole fast
  obtain ⟨rb,_⟩ := actual_layers hc x ht pole fast
  rw [sc] at a wl hg hj rb
  have tiny {i : ℕ} (hi : i%2=1) (h : view A τ P i=0) :
      A.valuation (P.coeff i)<A.valuation τ := by
    have q := reads.odd (i:=i) hn a.p hi
    have e := (red_vanish q.1).mp (q.2.trans h)
    rw [map_div₀] at e
    exact (div_lt_one₀ up).mp e
  have hp := tiny (by decide : (11:ℕ)%2=1) p11
  have h7 := tiny (by decide : (7:ℕ)%2=1) p7
  have hj' : A.valuation (L.coeff 3)<A.valuation τ := by
    have b := A.valuation.map_add_lt hj hp
    rwa [sub_add_cancel] at b
  have tn : w.t≠0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans pole).ne'
  have sn : w.s≠0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans (pole.trans hs)).ne'
  have h6 := force_sixth a hn hc.small two pole hs hC hh hv hw hl hu hf hg hj' wl hp h7
    p5 (nonzero_fifth hc x ht pole fast) (original_top x.val).1 rb
    (fun i hi => actual_equation x.val tn sn i (Or.inl hi))
  have f : view A τ L 6=0 := ((reads.even (i:=6) a.l (by decide)).2.symm.trans h6)
  exact seven_restrictions hc x ht sc
    (view_vanish hn wl (by decide)) f (view_vanish hn hg (by decide))
    (view_vanish hn hj' (by decide)) p11 p7 p5

#print axioms shift_bound
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
