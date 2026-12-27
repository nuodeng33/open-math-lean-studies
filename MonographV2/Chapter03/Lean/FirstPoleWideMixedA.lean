import FirstPoleWideMixed
import FirstPoleWideRowSeven
import FirstPoleWideRowFive
import FirstPoleWideTopRows
import FirstPoleWideTerms

/-! The projected fifth and seventh equations imply a zero sixth coefficient at the level of residues. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {T V W L P O : K[X]} {t c s r : K}

variable {A : ValuationSubring K} {τ h : K} {R S : K[X]}

theorem get_fifth (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (ht : 1<A.valuation t) (hs : A.valuation t<A.valuation s)
    (hv : Centered V 8) (hw : Centered W 4)
    (hu : A.valuation (t^2/s)≤1) (hsw : A.valuation (s*W.coeff 1)≤A.valuation τ)
    (w : A.valuation (W.coeff 1/τ)<1) (hr : A.valuation (r/τ)<1)
    (hR : (parityGrade A.valuation (A.valuation τ)).Good R)
    (hS : reads A (cut V 5 S/τ) (2*red A (L.coeff 6)*view A τ V 5))
    (e : mainEq V W L P R S h r (t/s) (t^2/s) 5) :
    reads A (L.coeff 5/τ/(t/s))
      (2*red A (L.coeff 6)*view A τ V 5+red A (t^2/s)*view A τ V 5) := by
  have m := rescale_le hn (bounded_cut _ _ V R 5 a.v0 hR)
  rw [show (5:ℕ)%2=1 from rfl,pow_one] at m
  have y : A.valuation ((cut V 5 R-3*r)/τ)≤1 := by
    rw [sub_div,mul_div_assoc]
    exact A.valuation.map_sub_le m (triple (reads.of_lt hr)).1
  unfold mainEq at e
  rw [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero,ite_eq_right (by decide : (5:ℕ)≠3),mul_zero,sub_zero,
    show W.coeff (5-1)=1 from hw.top,mul_one,(slope_slots hv hw).2.1,
    (axis_slots (V:=V) hw h).2.1,mul_zero,add_zero] at e
  exact fifth_balance hn ht hs hu hsw (reads.of_lt w)
    (reads.odd (i:=5) hn a.v0 (by decide)) (a.v0 4).1 y hS e

theorem get_seventh [CharZero (ResidueField A)]
    (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (sn : s≠0)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (hu : A.valuation (t^2/s)≤1) (hsw : A.valuation (s*W.coeff 1/τ)<1)
    (hr : reads A (cut V 7 R/τ) 0)
    (hS : reads A (t*cut V 7 S/τ)
      (red A (t^2/s)*(red A (L.coeff 6)*view A τ V 5-
        2*(2*red A (L.coeff 6)*view A τ V 5+red A (t^2/s)*view A τ V 5))))
    (e : mainEq V W L P R S h r (t/s) (t^2/s) 7)
    (hf : red A (L.coeff 6)= -3*red A (t^2/s)) (hb : view A τ V 5≠0) :
    red A (L.coeff 6)=0 := by
  unfold mainEq at e
  rw [ite_eq_right (by decide : (7:ℕ)≠3),sub_zero,ite_eq_right (by decide : (7:ℕ)≠3),mul_zero,sub_zero,
    show W.coeff (7-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    mul_zero,sub_zero,coeff_eq_zero_above hl (by decide : 6<7),zero_add,
    (slope_slots hv hw).2.2.2,(axis_slots (V:=V) hw h).2.2.2,
    mul_zero,mul_zero,add_zero,mul_zero,sub_zero] at e
  exact seventh_balance hn sn (a.v0 6).1 hu hsw hr hS e hf hb

#print axioms get_fifth
#print axioms get_seventh
end

section
variable {T V W L P O : K[X]} {t c s r : K}

variable {A : ValuationSubring K} {τ : K}

theorem force_sixth [CharZero K] [CharZero (ResidueField A)]
    (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (htau : A.valuation τ<1) (two : A.valuation 2=1)
    (ht : 1<A.valuation t) (hs : A.valuation t<A.valuation s)
    (hc : A.valuation c≤A.valuation s) (hh : A.valuation (W.coeff 2/2)≤1)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (hu : A.valuation (t^2/s)≤1) (hf : red A (L.coeff 6)= -3*red A (t^2/s))
    (hg : A.valuation (L.coeff 5)<A.valuation τ)
    (hj : A.valuation (L.coeff 3)<A.valuation τ)
    (hw1 : A.valuation (W.coeff 1)<A.valuation τ)
    (hp : A.valuation (P.coeff 11)<A.valuation τ)
    (hp7 : A.valuation (P.coeff 7)<A.valuation τ)
    (hp5 : view A τ P 5=view A τ P 8*view A τ V 5) (hb : view A τ V 5≠0)
    (rows : Top T V W L P O t c s r)
    (hR : (parityGrade A.valuation (A.valuation τ)).Good
      (reducedBase T V W L P O t c s r))
    (eq : ∀ i : ℕ, 4 < i → mainEq V W L P
      (reducedBase T V W L P O t c s r) (reducedSlope T V W L P t c s r)
      (W.coeff 2/2) r (t/s) (t^2/s) i) :
    red A (L.coeff 6)=0 := by
  let h := W.coeff 2/2
  let D := c-h*s
  let z := t⁻¹
  let b := z*r
  let d := z*D
  have up : 0<A.valuation τ := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have sp := zero_lt_one.trans (ht.trans hs)
  have tn := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ht).ne'
  have sn := A.valuation.ne_zero_iff.mp sp.ne'
  have sq : A.valuation (t^2)≤A.valuation s := by
    rw [map_div₀] at hu
    exact (div_le_one₀ sp).mp hu
  have hr := rows.r_small a up two (ht.trans hs) hc hs.le hp hp7
  have wl := rows.l_small a up two (ht.trans hs) hc hs sq hp hp7 hg
  have center := rows.center a htau (hr.trans htau).le (ht.trans hs) hs hu
    (h:=h) (mul_div_cancel₀ _ two_ne_zero)
  have bd : A.valuation D≤1 := by
    have p : A.valuation (2*D)≤1 := center.1
    rwa [map_mul,two,one_mul] at p
  have hz : A.valuation z<1 := by unfold z;rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  have hd : A.valuation d<1 := by
    unfold d
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le bd).trans_lt hz
  have br : A.valuation b<A.valuation τ := by
    unfold b
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hz.le).trans_lt hr
  have sm {x : K} (e : A.valuation x<A.valuation τ) : A.valuation (x/τ)<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ up).mpr e
  have h5 : reads A (P.coeff 5/τ) (red A (P.coeff 8)*view A τ V 5) := by
    have m := reads.odd (i:=5) hn a.p (by decide)
    rw [hp5,←(reads.even (i:=8) a.p (by decide)).2] at m
    exact m
  have h1 := fifth_slope a hn hz hd (sm br) hh (br.trans htau) hl hw
    (sm hg) (sm hj) (sm hp)
  have k := get_fifth a hn ht hs hv hw hu wl.le (sm hw1) (sm hr) hR h1 (eq 5 (by decide))
  have m := seventh_slope a hn tn sn hv hw hl (sm hr) hh center
    (reads.of_lt (sm hp)) (reads.of_lt (sm hp7)) h5 hu k
  have q := seventh_base a hn htau.le hz hd.le (sm br) hv hw hl
    (sm hg) (sm hj) (sm hw1) (sm hp)
  exact get_seventh a hn sn hv hw hl hu (sm wl) q m (eq 7 (by decide)) hf hb

#print axioms force_sixth
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
