import FirstPoleWideLinear
import FirstPoleDirection

/-! Normalize the odd slope. Keep the octic correction from projection and the finite product of the pole with the fifth slot. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {A : ValuationSubring K} {τ z d b h : K}
variable {T V W L P O : K[X]} {t c s r : K}

theorem fifth_row (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (hz : A.valuation z<1) (hd : A.valuation d<1)
    (hb : A.valuation (b/τ)<1) (hh : A.valuation h≤1)
    (g : A.valuation (L.coeff 5/τ)<1) (j : A.valuation (L.coeff 3/τ)<1)
    (p : A.valuation (P.coeff 11/τ)<1) :
    reads A ((linear T V W L P z d b h).coeff 5/τ) 0 := by
  have v3 : reads A (V.coeff 3/τ) (view A τ V 3) := reads.odd hn a.v0 (by decide)
  have v5 : reads A (V.coeff 5/τ) (view A τ V 5) := reads.odd hn a.v0 (by decide)
  have p3 : reads A (P.coeff 3/τ) (view A τ P 3) := reads.odd hn a.p (by decide)
  have p5 : reads A (P.coeff 5/τ) (view A τ P 5) := reads.odd hn a.p (by decide)
  have dd := reads.of_lt hd
  have bb := reads.of_lt hb
  have zz := reads.of_lt hz
  have ee := reads.of_lt p
  have k := reads.of_le hh
  have v := ((((dd.mul v3).add (bb.mul (reads.of_le (a.v0 2).1))).add
    ((k.mul dd).mul v5)).add ((k.mul bb).mul (reads.of_le (a.v0 4).1))).twice
  have o := zz.mul (p3.add (k.mul p5))
  have l := ((reads.of_lt j).add (k.mul (reads.of_lt g))).twice
  have t := ((zz.mul (reads.of_le (a.t 4).1)).add (reads.of_le (a.w 4).1)).mul ee
  have m := ((((v.sub o).sub l).add t).add ee)
  simp only [zero_mul,mul_zero,zero_add,sub_zero] at m
  rw [linear_at _ _ _ _ _ _ _ _ _ 5 (by decide),ite_eq_left rfl]
  change reads A ((2*(d*V.coeff 3+b*V.coeff 2+h*d*V.coeff 5+h*b*V.coeff 4)-
    z*(P.coeff 3+h*P.coeff 5)-2*(L.coeff 3+h*L.coeff 5)+
    (z*T.coeff 4+W.coeff 4)*P.coeff 11+P.coeff 11)/τ) _
  convert m using 1
  ring

theorem eighth_row (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hz : A.valuation z<1) (hd : A.valuation d<1)
    (hb : A.valuation b<1) (hh : A.valuation h≤1)
    (hl : L.natDegree≤6) (hw : Centered W 4) :
    reads A ((linear T V W L P z d b h).coeff 8) (-(2*red A (L.coeff 6))) := by
  have dd := reads.of_lt hd
  have bb := reads.of_lt hb
  have zz := reads.of_lt hz
  have k := reads.of_le hh
  have v := (((((dd.mul (reads.of_le (a.v0 6).1)).add (bb.mul (reads.of_le (a.v0 5).1))).add
    ((k.mul dd).mul (reads.of_le (a.v0 8).1))).add
      ((k.mul bb).mul (reads.of_le (a.v0 7).1)))).twice
  have o := zz.mul ((reads.of_le (a.p 6).1).add (k.mul (reads.of_le (a.p 8).1)))
  have t := (zz.mul (reads.of_le (a.t 7).1)).mul (reads.of_le (a.p 11).1)
  have m := ((v.sub o).sub (reads.of_le (a.l 6).1).twice).add t
  simp only [zero_mul,mul_zero,sub_zero,zero_sub,add_zero] at m
  rw [linear_at _ _ _ _ _ _ _ _ _ 8 (by decide),ite_eq_right (by decide : (8:ℕ)≠5),
    coeff_eq_zero_above hl (by decide : 6 < 8),
    show W.coeff (8-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    mul_zero,add_zero,add_zero,add_zero]
  exact m

#print axioms fifth_row
#print axioms eighth_row
end

section
variable {T V W L P O : K[X]} {t c s r : K}


variable {A : ValuationSubring K} {τ z d b h D : K}
theorem fifth_slope (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (hz : A.valuation z<1) (hd : A.valuation d<1)
    (hb : A.valuation (b/τ)<1) (hh : A.valuation h≤1)
    (hb' : A.valuation b<1) (hl : L.natDegree≤6) (hw : Centered W 4)
    (g : A.valuation (L.coeff 5/τ)<1) (j : A.valuation (L.coeff 3/τ)<1)
    (p : A.valuation (P.coeff 11/τ)<1) :
    reads A (cut V 5 (linear T V W L P z d b h)/τ)
      (2*red A (L.coeff 6)*view A τ V 5) := by
  have f := fifth_row a hn hz hd hb hh g j p
  have e := eighth_row a hz hd hb' hh hl hw
  have k := f.sub (e.mul (reads.odd (i:=5) hn a.v0 (by decide)))
  rw [neg_mul,zero_sub,neg_neg] at k
  rw [cut,sub_div,mul_div_assoc]
  exact k

theorem seventh_slope (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (tn : t≠0) (sn : s≠0)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (hr : A.valuation (r/τ)<1) (hh : A.valuation h≤1)
    (e : reads A (2*D) (red A (t^2/s)*red A (L.coeff 6)+red A (P.coeff 8)))
    (p : reads A (P.coeff 11/τ) 0) (p7 : reads A (P.coeff 7/τ) 0)
    (p5 : reads A (P.coeff 5/τ) (red A (P.coeff 8)*view A τ V 5))
    (hu : A.valuation (t^2/s)≤1) {g : ResidueField A}
    (hg : reads A (L.coeff 5/τ/(t/s)) g) :
    reads A (t*cut V 7 (linear T V W L P t⁻¹ (t⁻¹*D) (t⁻¹*r) h)/τ)
      (red A (t^2/s)*(red A (L.coeff 6)*view A τ V 5-2*g)) := by
  have v := e.mul (reads.odd (i:=5) hn a.v0 (by decide))
  have k := reads.of_le hh
  have y := reads.of_lt hr
  have f := ((y.mul (reads.of_le (a.v0 4).1)).add
    ((k.mul y).mul (reads.of_le (a.v0 6).1))).twice
  have m := (((v.add f).sub (p5.add (k.mul p7))).sub
    ((reads.of_le hu).mul hg).twice).add ((reads.of_le (a.t 6).1).mul p)
  rw [cut,show V.coeff 7=0 from hv.prev (by decide),mul_zero,sub_zero,
    linear_at _ _ _ _ _ _ _ _ _ 7 (by decide),ite_eq_right (by decide),
    show V.coeff 7=0 from hv.prev (by decide),
    show W.coeff (7-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    coeff_eq_zero_above hl (by decide : 6 < 7)]
  change reads A (t*(2*(t⁻¹*D*V.coeff 5+t⁻¹*r*V.coeff 4+h*(t⁻¹*D)*0+
    h*(t⁻¹*r)*V.coeff 6)-t⁻¹*(P.coeff 5+h*P.coeff 7)-2*(L.coeff 5+h*0)+
    (t⁻¹*T.coeff 6+0)*P.coeff 11+0)/τ) _
  convert m using 1
  · field_simp
    ring
  ring

#print axioms fifth_slope
#print axioms seventh_slope
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
