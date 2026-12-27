import FirstPoleWideColumnB
import FirstPoleWideMixed

/-! The actual quotient equations now force a vanishing slope and a zero fifth residue. No bound on the second scalar was used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem tilt_values (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    reads A (tiltedRow x i).z (-3*(if i=6 then 1 else 0)) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r
  let S := reducedSlope T V W L P w.t w.c w.s w.r
  let Z := w.t/w.s
  let U := w.t^2/w.s
  let h := W.coeff 2/2
  have a : Integral A.valuation (oddScale A.valuation x) T V W L P (Y%ₘT) := bounded_section hc x ht
  have hw : Centered W 4 := w_top (AffineB.F_top _) (section_center _ _)
  obtain ⟨hs,hr,_,_,_,_⟩ := larger_shift hc x ht pole fast
  have tn : w.t≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans pole))
  have sp := zero_lt_one.trans (pole.trans hs)
  have sn : w.s≠0 := A.valuation.ne_zero_iff.mp sp.ne'
  obtain ⟨rb,sb⟩ := actual_layers hc x ht pole fast
  have eq : mainEq V W L P R S h w.r Z U i := actual_equation x.val tn sn i (by omega)
  have k : A.valuation (w.s*W.coeff 1)≤oddScale A.valuation x :=
    (sixth hc x ht pole fast).2.2
  have e := odd_target hc x ht pole fast
  rw [e] at a hr rb sb k
  exact vertical_shift (P:=P) (L:=L) (h:=h) (parameter_ne K) pole hs hw hr a.v0 a.w
    rb sb k hc.small hi eq

theorem tilt_pivot (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    A.valuation (w.x*w.s)≤1 ∧ A.valuation w.x<1 ∧
      A.valuation (w.u/w.s*w.t^2)≤1 ∧ view A (parameter K) (shiftR0 (Y/ₘT) V) 5=0 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let R := shiftR3 (Y/ₘT) V U
  let τ := parameter K
  have hn : τ≠0 := parameter_ne K
  have sc := odd_target hc x ht pole fast
  obtain ⟨hts,hr,_,_,_,_⟩ := larger_shift hc x ht pole fast
  have hs : 1 < A.valuation w.s := pole.trans hts
  have hsn : w.s≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hs))
  have tn : w.t≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans pole))
  obtain ⟨u2,u1,_,e5,_,_⟩ := directions hc x ht pole fast
  have d6 : (actualRow x 6).d=1 := by
    change shiftLin w.s w.r U 6/τ^(6%2)/w.s=1
    rw [shiftLin,ite_eq_left rfl,show (6:ℕ)%2=0 from rfl,pow_zero,div_one,div_self hsn]
  have rt : A.valuation (w.r/τ)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mpr (hr.trans_eq sc)
  have r5 : reads A (w.r/τ/w.s) 0 := by
    apply reads.of_lt
    apply tiny_factor zero_lt_one hs
    rw [mul_div_cancel₀ _ hsn]
    exact rt
  have d5 : reads A (actualRow x 5).d 0 := by
    change reads A (shiftLin w.s w.r U 5/τ^(5%2)/w.s) 0
    rw [shiftLin,ite_eq_right (by decide),ite_eq_left rfl,show (5:ℕ)%2=1 from rfl,pow_one]
    exact r5
  have d3 : reads A (actualRow x 3).d (view A τ V 5) := by
    change reads A (shiftLin w.s w.r U 3/τ^(3%2)/w.s) (view A τ V 5)
    rw [shiftLin,ite_eq_right (by decide),ite_eq_right (by decide),
      show (3:ℕ)%2=1 from rfl,pow_one,
      show (w.s*U.coeff 1+w.r*U.coeff 2)/τ/w.s =
        U.coeff 1/τ+w.r/τ/w.s*U.coeff 2 by field_simp]
    have p0 := u1.add (r5.mul u2)
    rw [zero_mul,add_zero] at p0
    exact p0
  have top5 : reads A (tiltedRow x 5).e (view A τ V 5) := by
    change reads A (R.coeff 5/τ^(5%2)) _
    rw [show (5:ℕ)%2=1 from rfl,pow_one]
    exact e5
  have z6 : reads A (tiltedRow x 6).z (-3) := by
    simpa only [ite_true,mul_one] using tilt_values hc x ht pole fast 6 (by decide)
  have z5 : reads A (tiltedRow x 5).z 0 := by
    simpa only [ite_eq_right (by decide : (5:ℕ)≠6),mul_zero] using
      tilt_values hc x ht pole fast 5 (by decide)
  have z3 : reads A (tiltedRow x 3).z 0 := by
    simpa only [ite_eq_right (by decide : (3:ℕ)≠6),mul_zero] using
      tilt_values hc x ht pole fast 3 (by decide)
  have b : view A τ V 5≠0 := nonzero_fifth hc x ht pole fast
  have facts := upper_regular (tilt_actual x hsn tn 6 (by decide))
    (tilt_actual x hsn tn 5 (by decide)) (tilt_actual x hsn tn 3 (by decide))
    (tilt_integral hc x ht sc 6 z6.1 (by rw [d6,map_one]))
    (tilt_integral hc x ht sc 5 z5.1 d5.1) (tilt_integral hc x ht sc 3 z3.1 d3.1)
    hs d6 d5.2 (d3.2.trans_ne b) (z6.2.trans_ne (by norm_num)) z5.2 z3.2 (top5.2.trans_ne b)
  exact facts

#print axioms tilt_values
#print axioms tilt_pivot
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
