import FirstPoleWideRowUpper
import FirstPoleWideSupport
import FirstPoleWideBasis

/-! Recover both original pivots and the three normalized quotient equations with no condition on the quartic pole other than the window bounds. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

variable {A : ValuationSubring K} {ω z : K} {Y T : K[X]} {t c s r : K}
variable (h : Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) t c s r z)
include h

theorem Window.cubics (hy : Centered Y 32) (ht : Centered T 12) :
    let v := view A ω (vOf Y T)
    let w := view A ω (wOf Y T)
    let R := row ω Y T s r
    red A (R 6).e=firstK v w ∧ red A (R 5).e=directionL v w ∧
    red A (R 3).e=thirdCubic v w := by
  intro v w R
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let D := shiftR3 (Y/ₘT) V U
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have m := reads.odd (i:=1) h.ne h.good.w (by decide)
  have j := reads.odd (i:=3) h.ne h.good.v0 (by decide)
  obtain ⟨a6,a5,a3,x2,x1,_⟩ := top_three hy ht
  refine ⟨?_,?_,?_⟩
  · change red A (D.coeff 6/ω^(6%2))=_
    unfold D U V W
    rw [show (6:ℕ)%2=0 by decide,pow_zero,div_one,a6]
    exact (a.sub k.twice).2
  · change red A (D.coeff 5/ω^(5%2))=_
    unfold D U V W
    rw [show (5:ℕ)%2=1 by decide,pow_one,a5,sub_div,mul_div_assoc]
    exact (b.sub m.twice).2
  change red A (D.coeff 3/ω^(3%2))=_
  unfold D U V W
  rw [show (3:ℕ)%2=1 by decide,pow_one,a3,x2,x1]
  have q := ((b.sub m).twice.mul (a.sub k)).sub j
  unfold thirdCubic
  convert q.2 using 2
  ring

#print axioms Window.cubics
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


variable {ω : K}

theorem original_pivot (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁))
    (scale : A.valuation ω=oddScale A.valuation x) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let z := w.t⁻¹
    Window A ω T V W L P (Y%ₘT) w.t w.c w.s w.r z →
    1≤A.valuation (z^2*w.c) →
    Pivot A w.x w.u (adjustedH V W/ω) (adjustedJ W L/ω)
      (view A ω V) (view A ω W) (view A ω L) (view A ω P) (row ω Y T w.s w.r) := by
  intro w Y T V W L P z h m
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have j : w.x*(adjustedJ W L/ω)=adjustedN V P/ω := by
    have a := high_eq_seven hy w
    have q : (secS Y w).coeff 7=0 := congrFun (original_rows x.val) 0
    change (secS Y w).coeff 7=P.coeff 7+
      w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T at a
    rw [q] at a
    rw [←mul_div_assoc,adjustedJ,adjustedN,show P.coeff 11=w.x*hOf Y T from ok.P11,
      show L.coeff 5=w.g from ok.L5,show L.coeff 6=w.f from ok.L6]
    congr 1
    linear_combination -a
  have p : w.x*(adjustedH V W/ω)=P.coeff 11/ω := by
    rw [←mul_div_assoc]
    exact congrArg (fun a : K => a/ω) (show w.x*adjustedH V W=P.coeff 11 from ok.P11.symm)
  have ha : A.valuation (parameter K)≤A.valuation ω := by
    rw [scale]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have g := target_grade A.valuation (A.valuation ω) hc x ha
  obtain ⟨_,_,hs,hr,_,_⟩ := h.upper_bound m
  have hp := (h.upper_small m).2
  have e := reads.odd (i:=11) h.ne h.good.p (by decide)
  have sm : A.valuation (w.x*(adjustedH V W/ω))<1 := by
    rw [p]
    exact (red_vanish e.1).mp (e.2.trans hp)
  have nf : reads A (w.x*(adjustedJ W L/ω)) (directionN (view A ω V) (view A ω P)) := by
    rw [j]
    exact h.n_read
  obtain ⟨a6,a5,a3⟩ := h.cubics hy ok.cent
  refine ⟨?_,h.h_read,h.j_read,sm,nf,hp⟩
  exact ⟨h.row_integral hy ok.cent g hs hr hp, row_equation ω x.val,
    h.row_entry hy ok.cent ok.P10 p9 hp,fun i _ => (h.read_minor hp i).2,a6,a5,a3⟩

#print axioms original_pivot
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
