import FirstPoleWideSystem
import FirstPoleWideFirst
import FirstPoleWideMeasure
import FirstPoleWideStrong
import FirstPoleWideThin
import FirstPolePSigned

/-! The constant shift is smaller than the quartic parameter squared. The odd layer must precede the target scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem target_pole_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (scale : oddScale A.valuation x=A.valuation (parameter K)) :
    let w := origInput x.val
    ¬1<A.valuation ((w.t⁻¹)^2*w.c) := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro w m
  let ω := parameter K
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let z := w.t⁻¹
  let R := row ω Y T w.s w.r
  have hn := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have h := actual_window hc x ht pole hn scale.symm hc.small
  have piv := original_pivot hc x scale.symm h m.le
  have label := (upper_labels hc x ht hn scale.symm).1 rfl
  obtain ⟨p,j⟩ := original_products x.val ω
  have side (i : ℕ) (_ : low i) : (R i).z=minorF ω L P i := rfl
  have near := h.small_correction hy ok.cent ok.P10 p9 (h.upper_small m.le).1
  apply no_two_extra hc x ht scale
  refine h.large_count m side near piv p j ?_ label
  intro D b v3 i hi
  obtain ⟨hs,hr,_,_,_,_⟩ := h.upper_bound m.le
  obtain ⟨sa,rb⟩ := silent_shifts (D:=D) hn hc.small m hs hr
  exact h.auxiliary_known ok.cent ok.z0 ok.z4 ok.P10 p9 sa rb b v3
    (h.pole_vanish m).1 i hi

theorem target_small (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (scale : oddScale A.valuation x=A.valuation (parameter K)) :
    let w := origInput x.val
    A.valuation ((w.t⁻¹)^2*w.c)<1 :=
  lt_of_le_of_ne (le_of_not_gt (target_pole_impossible hc x ht pole scale))
    (target_unit_impossible hc x ht pole scale)

#print axioms target_pole_impossible
#print axioms target_small
end

section
section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem unit_early (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (scale : A.valuation ω=oddScale A.valuation x)
    (large : A.valuation (parameter K)<A.valuation ω) :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let z := a.t⁻¹
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z → A.valuation (z^2*a.c)=1 → False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P z h m
  let v := view A ω V
  let w := view A ω W
  let l := view A ω L
  let p := view A ω P
  let q := red A (z^2*a.c)
  have nq : q≠0 := fun e => (not_lt_of_ge m.ge) ((red_vanish m.le).mp e)
  have two : 2*q≠0 := mul_ne_zero two_ne_zero nq
  have e := original_pivot hc x scale h m.ge
  obtain ⟨k,g,j⟩ := h.unit_three m
  obtain ⟨n,y⟩ := e.angle nq k g j (h.unit_row m)
  obtain ⟨lab,small⟩ := (upper_labels hc x ht h.ne scale).2 large
  obtain ⟨d,u⟩ := (residual_labels_split y).1 lab
  have j0 : directionJ w l=0 := (mul_eq_zero.mp (j.symm.trans d)).resolve_left two
  have p0 := e.pzero
  have p7 := e.second n
  have m0 : directionL v w≠0 := by
    intro r
    obtain ⟨_,wl⟩ := split_odd small r
    have g0 : l 5=0 := (mul_eq_zero.mp (g.symm.trans r)).resolve_left two
    apply not_flat hc x ht h.ne scale large wl g0
    unfold directionJ at j0
    change w 1=0 at wl
    change p 11=0 at p0
    rw [g0,wl,mul_zero,zero_mul,sub_zero,sub_zero] at j0
    exact j0.trans p0.symm
  have k0 : firstK v w=0 := (mul_eq_zero.mp u).resolve_right m0
  have f0 : l 6=0 := (mul_eq_zero.mp (k.symm.trans k0)).resolve_left two
  have b : v 5≠0 := by
    intro h0
    apply m0
    change 3*v 5+2*w 1=0 at small
    unfold directionL
    linear_combination 4*h0-small
  exact early_exclusion hc x large h b f0 j0 p0 p7 (Or.inl k0)

#print axioms unit_early
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem pole_early (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (scale : A.valuation ω=oddScale A.valuation x)
    (large : A.valuation (parameter K)<A.valuation ω) :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let z := a.t⁻¹
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z → 1<A.valuation (z^2*a.c) → False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P z h m
  let v := view A ω V
  let w := view A ω W
  let l := view A ω L
  let p := view A ω P
  obtain ⟨lab,small⟩ := (upper_labels hc x ht h.ne scale).2 large
  have f : Vanishing l p := (h.pole_vanish m).1
  have j : directionJ w l=0 := by
    rw [directionJ,f.l3,f.l5,f.l6,mul_zero,mul_zero,sub_zero,sub_zero]
  have nz : directionL v w≠0 := by
    intro e
    have y := (split_odd small e).2
    exact not_flat hc x ht h.ne scale large y f.l5 (f.l3.trans f.p11.symm)
  have nb : v 5≠0 := by
    intro e
    apply nz
    change 3*v 5+2*w 1=0 at small
    unfold directionL
    linear_combination 4*e-small
  apply early_exclusion hc x large h nb f.l6 j f.p11 f.p7
  by_cases k : firstK v w=0
  · exact Or.inl k
  have theta : directionH v w≠0 := by
    intro e
    have p : (15:ResidueField A)*firstK v w*directionL v w=0 := by
      linear_combination 24*e-lab
    exact (mul_ne_zero (mul_ne_zero (by norm_num) k) nz) p
  have b := original_pivot hc x scale h m.le
  have tiny := b.tiny theta
  have unit := val_unit h.h_read theta
  have pr : V.coeff 6*P.coeff 11=P.coeff 9 := by
    have ok : SectionOK Y a T := sectionT_ok (AffineB.F_top _) a
    change (vOf Y T).coeff 6*(pOf Y T).coeff 11=(pOf Y T).coeff 9
    rw [ok.P9,ok.P11,mul_assoc]
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y a T := sectionT_ok hy a
  have p0 : A.valuation (z^2*a.c*a.x)<1 := by
    have r := (h.upper_small m.le).1
    have q := (original_products x.val ω).1
    rw [mul_div_assoc,←q,←mul_assoc,map_mul,unit,mul_one] at r
    exact r
  have ts : A.valuation (z^2*a.c*z*a.x)<1 := by
    rw [mul_right_comm]
    exact coefficient_suppressed h.tiny.le p0
  have side (i : ℕ) (_ : low i) : (row ω Y T a.s a.r i).z=minorF ω L P i := rfl
  have near := h.small_correction hy ok.cent ok.P10 pr.symm (h.upper_small m.le).1
  obtain ⟨d,c6,c5,_⟩ := h.align m b.link side near tiny ts (Or.inl k)
  exact Or.inr ⟨f.l5,d,c6,c5⟩

#print axioms pole_early
end
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem below_square (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (hω : oddScale A.valuation x<1) :
    let w := origInput x.val
    A.valuation ((w.t⁻¹)^2*w.c)<1 := by
  intro w
  obtain ⟨ω,hn,scale,d⟩ := representative A.valuation x
  rcases d with rfl|big
  · exact target_small hc x ht pole scale.symm
  have win := actual_window hc x ht pole hn scale (scale.trans_lt hω)
  exact lt_of_le_of_ne (le_of_not_gt (pole_early hc x ht scale big win))
    (unit_early hc x ht scale big win)

theorem precedes_target (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t) :
    A.valuation (parameter K)<oddScale A.valuation x := by
  let : CharZero (ResidueField A) := residual_charZero hc
  have bound : A.valuation (parameter K)≤oddScale A.valuation x :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine lt_of_le_of_ne bound ?_
  intro e
  have win := actual_window hc x ht pole (parameter_ne K) e hc.small
  obtain ⟨_,_,h,prod⟩ := win.tiny_direction (target_small hc x ht pole e.symm)
  have lab := (upper_labels hc x ht (parameter_ne K) e).1 rfl
  apply lab
  linear_combination 24*h-15*prod

#print axioms below_square
#print axioms precedes_target
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
