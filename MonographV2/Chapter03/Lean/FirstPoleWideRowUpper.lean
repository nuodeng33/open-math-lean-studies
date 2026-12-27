import FirstPoleWideFront
import FirstPoleWideData
import FirstPoleWideLogic

/-! Three normalized rows determine the leading relation for a unit ratio. A pole in this ratio forces five zero residues through the corrected seventh row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.upper_bound (m : 1≤A.valuation (z^2*c)) :
    let q := z^2*c
    A.valuation (q*s)≤1 ∧ A.valuation (q*r)≤A.valuation ω ∧
      A.valuation s≤1 ∧ A.valuation r≤A.valuation ω ∧
      A.valuation (z*c*P.coeff 11)≤A.valuation ω ∧
      A.valuation (q*P.coeff 11)≤A.valuation z*A.valuation ω :=
  h.top.ratio_products h.good h.small.le h.tiny.le h.inv h.shift h.linear h.two m

theorem Window.upper_small (m : 1≤A.valuation (z^2*c)) :
    let q := z^2*c
    A.valuation (q*P.coeff 11/ω)<1 ∧ view A ω P 11=0 := by
  intro q
  obtain ⟨_,_,_,_,_,p⟩ := h.upper_bound m
  have y : 0<A.valuation ω := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne)
  have a : A.valuation (q*P.coeff 11)<A.valuation ω :=
    p.trans_lt ((mul_lt_mul_of_pos_right h.tiny y).trans_eq (one_mul _))
  have e : A.valuation (P.coeff 11)<A.valuation ω := by
    rw [map_mul] at a
    exact (le_mul_of_one_le_left zero_le m).trans_lt a
  refine ⟨?_,view_vanish h.ne e (by decide)⟩
  rw [map_div₀]
  exact (div_lt_one₀ y).mpr a

theorem Window.three_inputs (m : 1≤A.valuation (z^2*c)) (i : ℕ) (hi : low i) :
    let q := z^2*c
    ∃ R : K, A.valuation R≤1 ∧ shiftD ω V W i=
      2*q*minorF ω L P i +q*z*readP ω V P i +z*R := by
  intro q
  let G := variation T V W L P O z s r (q*s) (q*r) (z*c*P.coeff 11)
  obtain ⟨b,d,hs,hr,hp,_⟩ := h.upper_bound m
  have a := h.good.variation_good h.small.le h.tiny.le hs hr b d hp
  have high : 4 < i ∨ i=3 := by unfold low at hi;omega
  refine ⟨cut V i G/ω^(i%2),rescale_le h.ne (bounded_cut _ _ _ _ _ h.good.v0 a),?_⟩
  have eq := scaled_main T V W L P O t s r c z h.inv h.oct h.quart h.deg
    i high (h.projected i high)
  change (-cut V i (W*W)) =
    2*q*(L.coeff i-(if i=3 then P.coeff 11 else 0))+q*z*cut V i P+z*cut V i G at eq
  unfold shiftD minorF readP
  rw [eq]
  ring

theorem Window.unit_entries (m : A.valuation (z^2*c)=1) (i : ℕ) (hi : low i) :
    direction (view A ω V) (view A ω W) i=2*red A (z^2*c)*view A ω L i := by
  obtain ⟨_,k,e⟩ := h.three_inputs m.ge i hi
  exact unit_main h.tiny m (h.read_direction i hi) (h.read_minor (h.upper_small m.ge).2 i)
    (h.read_entry i).1 k e

theorem Window.pole_entries [CharZero (ResidueField A)]
    (m : 1<A.valuation (z^2*c)) (i : ℕ) (hi : low i) : view A ω L i=0 := by
  obtain ⟨_,k,e⟩ := h.three_inputs m.le i hi
  have x := twice_main h.tiny m.le (h.read_direction i hi) (h.read_minor (h.upper_small m.le).2 i)
    (h.read_entry i).1 k e
  have t : A.valuation (z^2*c)⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ m
  rw [(reads.of_lt t).2,zero_mul] at x
  exact (mul_eq_zero.mp x.symm).resolve_left two_ne_zero

#print axioms Window.upper_small
#print axioms Window.three_inputs
#print axioms Window.unit_entries
#print axioms Window.pole_entries
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h
theorem Window.linear_read : A.valuation (z*r/ω)≤1 := by
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr h.linear

theorem Window.read_seventh :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let x := red A (z*s)
    let y := red A (z*r/ω)
    reads A (z^2*c*(adjustedN V P/ω))
      (directionJ w l-p 11-firstK v w*l 5-directionL v w*l 6+2*x*l 5+2*y*l 6) := by
  intro v w l p x y
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have m := reads.odd (i:=1) h.ne h.good.w (by decide)
  have f := reads.even (i:=6) h.good.l (by decide)
  have g := reads.odd (i:=5) h.ne h.good.l (by decide)
  have n := reads.odd (i:=11) h.ne h.good.p (by decide)
  have s1 := (reads.of_le h.shift).twice.mul g
  have t1 := (reads.of_le h.linear_read).twice.mul f
  have r0 := h.good.remaining_bound h.small.le h.tiny.le h.shift h.linear
  have rem : A.valuation (rem7 T V W P O z (z*s) (z*r)/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr r0
  have small := (reads.of_lt h.tiny).mul (reads.of_le rem)
  have col := ((((((h.j_read.sub n).sub ((a.sub k.twice).mul g)).sub
    ((b.sub m.twice).mul f)).add s1).add t1).sub small)
  rw [zero_mul,sub_zero] at col
  have row := h.top.row_seven h.div h.oct h.quart h.deg h.inv (h.projected 7 (by decide))
  dsimp only at row
  unfold firstK directionL
  convert col using 1
  unfold adjustedJ adjustedN
  linear_combination -row/ω

#print axioms Window.read_seventh
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.short_shift (m : 1≤A.valuation (z^2*c)) :
    red A (z*s)=0 ∧ red A (z*r/ω)=0 := by
  obtain ⟨_,_,hs,hr,_,_⟩ := h.upper_bound m
  have tiny {a : K} (e : A.valuation a≤1) : A.valuation (z*a)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le e).trans_lt h.tiny
  have ro : A.valuation (r/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr hr
  rw [mul_div_assoc]
  exact ⟨(reads.of_lt (tiny hs)).2,(reads.of_lt (tiny ro)).2⟩

theorem Window.short_seventh (m : 1≤A.valuation (z^2*c)) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    reads A (z^2*c*(adjustedN V P/ω))
      (directionJ w l-firstK v w*l 5-directionL v w*l 6) := by
  obtain ⟨x,y⟩ := h.short_shift m
  have e := h.read_seventh
  dsimp only at e
  simpa only [x,y,(h.upper_small m).2,mul_zero,zero_mul,add_zero,sub_zero] using e

theorem Window.unit_row (m : A.valuation (z^2*c)=1) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let q := red A (z^2*c)
    firstK v w*l 5+directionL v w*l 6-directionJ w l+q*directionN v p=0 := by
  intro v w l p q
  have t := ((reads.of_le m.le).mul h.n_read).2.symm.trans (h.short_seventh m.ge).2
  change q*directionN v p=directionJ w l-firstK v w*l 5-directionL v w*l 6 at t
  linear_combination t

theorem Window.unit_three (m : A.valuation (z^2*c)=1) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let q := red A (z^2*c)
    firstK v w=2*q*l 6 ∧ directionL v w=2*q*l 5 ∧
      directionH v w=2*q*directionJ w l := by
  intro v w l q
  have a : firstK v w=2*q*l 6 := h.unit_entries m 6 (by decide)
  have b : directionL v w=2*q*l 5 := h.unit_entries m 5 (by decide)
  have d : v 3-2*w 2*w 1=2*q*l 3 := h.unit_entries m 3 (by decide)
  refine ⟨a,b,?_⟩
  unfold firstK at a
  unfold directionL at b
  unfold directionH directionJ
  linear_combination d-w 1*a-w 2*b

theorem Window.pole_vanish [CharZero (ResidueField A)] (m : 1<A.valuation (z^2*c)) :
    Vanishing (view A ω L) (view A ω P) ∧
    A.valuation (z^2*c*(adjustedN V P/ω))<1 := by
  have f := h.pole_entries m 6 (by decide)
  have g := h.pole_entries m 5 (by decide)
  have j := h.pole_entries m 3 (by decide)
  have u := (h.upper_small m.le).2
  have b : reads A (z^2*c*(adjustedN V P/ω)) 0 := by
    simpa only [directionJ,f,g,j,mul_zero,sub_zero] using h.short_seventh m.le
  have y := (red_vanish b.1).mp b.2
  have p : A.valuation (adjustedN V P/ω)<1 := by
    have r := y
    rw [map_mul] at r
    exact (le_mul_of_one_le_left zero_le m.le).trans_lt r
  have n := equal_read_zero h.n_read p
  rw [directionN,u,mul_zero,zero_sub,neg_eq_zero] at n
  exact ⟨⟨f,g,j,n,u⟩,y⟩

#print axioms Window.unit_row
#print axioms Window.unit_three
#print axioms Window.pole_vanish
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
