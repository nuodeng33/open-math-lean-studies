import MAISO4Cone
/-! # A kernel check for each activation cone -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

def check (a b c s u v w x y z : Tag) : Bool :=
  let hp := ((((s.raise 5).plus (x.raise 5)).plus (y.raise 5)).plus (z.raise 5))
  let hn := (((u.raise 5).plus (v.raise 5)).plus (w.raise 5))
  let mp := (((a.mulN 5).times ((s.raise 4).plus (x.raise 4))).plus hn)
  let mn := (((a.mulN 5).times ((u.raise 4).plus (v.raise 4))).plus hp)
  let l := ((b.raise 2).plus (c.raise 2))
  let d := ((a.raise 2).plus l)
  let gp := (((((d.raise 4).mulN 750264).times l).plus ((((a.raise 2).mulN 250000).times (d.raise 3)).times l)).plus ((((a.raise 6).mulN 12540).times (b.raise 2)).times (c.raise 2)))
  let gn := (((((a.raise 4).mulN 25080).times l).times (b.raise 2)).times (c.raise 2))
  let pp := (((((a.raise 3).times b).times c).times ((hp.times gp).plus (hn.times gn))).plus (((((d.raise 4).mulN 25000).times l).times mp).times mn))
  let nn := (((((a.raise 3).times b).times c).times ((hp.times gn).plus (hn.times gp))).plus ((((d.raise 4).mulN 12500).times l).times ((mp.raise 2).plus (mn.raise 2))))
  passes pp nn

def score (a b c s u v w x y z : ℝ) : Prop :=
  let hp := s^5 + x^5 + y^5 + z^5
  let hn := u^5 + v^5 + w^5
  let mp := 5*a*(s^4+x^4)+hn
  let mn := 5*a*(u^4+v^4)+hp
  let l := b^2+c^2
  let d := a^2+l
  let gp := 750264*d^4*l+250000*a^2*d^3*l+12540*a^6*b^2*c^2
  let gn := 25080*a^4*l*b^2*c^2
  let pp := a^3*b*c*(hp*gp+hn*gn)+25000*d^4*l*mp*mn
  let nn := a^3*b*c*(hp*gn+hn*gp)+12500*d^4*l*(mp^2+mn^2)
  nn ≤ pp

set_option maxHeartbeats 1600000 in
theorem check_sound
    {i j k m a b c s u v w x y z : ℝ} {A B C S U V W X Y Z : Tag}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (ha : Rep i j k m 1 A a) (hb : Rep i j k m 1 B b) (hc : Rep i j k m 1 C c)
    (hs : Rep i j k m 1 S s) (hu : Rep i j k m 1 U u) (hv : Rep i j k m 1 V v)
    (hw : Rep i j k m 1 W w) (hx : Rep i j k m 1 X x) (hy : Rep i j k m 1 Y y)
    (hz : Rep i j k m 1 Z z)
    (h : check A B C S U V W X Y Z) : score a b c s u v w x y z := by
  have hhp := ((((hs.raise 5).plus (hx.raise 5)).plus (hy.raise 5)).plus (hz.raise 5))
  have hhn := (((hu.raise 5).plus (hv.raise 5)).plus (hw.raise 5))
  have hmp := (((Rep.mulN 5 ha).times ((hs.raise 4).plus (hx.raise 4))).plus hhn)
  have hmn := (((Rep.mulN 5 ha).times ((hu.raise 4).plus (hv.raise 4))).plus hhp)
  have hl := ((hb.raise 2).plus (hc.raise 2))
  have hd := ((ha.raise 2).plus hl)
  have hgp := ((((Rep.mulN 750264 (hd.raise 4)).times hl).plus (((Rep.mulN 250000 (ha.raise 2)).times (hd.raise 3)).times hl)).plus (((Rep.mulN 12540 (ha.raise 6)).times (hb.raise 2)).times (hc.raise 2)))
  have hgn := ((((Rep.mulN 25080 (ha.raise 4)).times hl).times (hb.raise 2)).times (hc.raise 2))
  have hpp := (((((ha.raise 3).times hb).times hc).times ((hhp.times hgp).plus (hhn.times hgn))).plus ((((Rep.mulN 25000 (hd.raise 4)).times hl).times hmp).times hmn))
  have hnn := (((((ha.raise 3).times hb).times hc).times ((hhp.times hgn).plus (hhn.times hgp))).plus (((Rep.mulN 12500 (hd.raise 4)).times hl).times ((hmp.raise 2).plus (hmn.raise 2))))
  have hfin := sound hi hj hk hm hpp hnn h
  simp only [Nat.cast_ofNat] at hfin
  exact hfin

theorem split_score {a b c s u v w x y z : ℝ}
    (h : score a b c s u v w x y z) :
    let hp := s^5 + x^5 + y^5 + z^5
    let hn := u^5 + v^5 + w^5
    let mp := 5*a*(s^4+x^4)+hn
    let mn := 5*a*(u^4+v^4)+hp
    let l := b^2+c^2
    let d := a^2+l
    0 ≤ a^3*b*c*(hp-hn)*G a b c - 12500*d^4*l*(mp-mn)^2 := by
  let l := b^2+c^2
  let d := a^2+l
  let gp := 750264*d^4*l+250000*a^2*d^3*l+12540*a^6*b^2*c^2
  let gn := 25080*a^4*l*b^2*c^2
  have hg : G a b c = gp-gn := by unfold G gp gn d l;dsimp;ring
  have hid (hp hn mp mn d l u : ℝ) :
      u*(hp*gn+hn*gp)+12500*d^4*l*(mp^2+mn^2) ≤
      u*(hp*gp+hn*gn)+25000*d^4*l*mp*mn →
      0 ≤ u*(hp-hn)*(gp-gn)-12500*d^4*l*(mp-mn)^2 := by
    intro hh
    linarith only [hh]
  rw [hg]
  exact hid _ _ _ _ _ _ _ h

#print axioms check_sound
end Pack

end
end MAIS.O4.Dense
