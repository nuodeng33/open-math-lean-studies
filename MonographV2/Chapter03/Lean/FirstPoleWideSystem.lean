import FirstPoleWideFactors
import FirstPoleWideMeasure

/-! The corrected third equation and the three possible multiplier regimes at a pole of the constant ratio. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}


def mixedP (ω : K) (V W P : K[X]) :=
  readP ω V P 3-W.coeff 2*readP ω V P 5-W.coeff 1/ω*readP ω V P 6

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.read_mixed :
    reads A (mixedP ω V W P)
      (joint_entry (view A ω V) (view A ω W) (view A ω P)) := by
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  exact ((h.read_entry 3).sub (k.mul (h.read_entry 5))).sub (l.mul (h.read_entry 6))

theorem Window.corrected (m : 1<A.valuation (z^2*c)) :
    let q := z^2*c
    ∃ R : K, A.valuation R≤1 ∧ adjustedH V W/ω=
      2*q*((adjustedJ W L-P.coeff 11)/ω)+q*z*mixedP ω V W P+z*R := by
  intro q
  obtain ⟨r6,b6,u6⟩ := h.three_inputs m.le 6 (by decide)
  obtain ⟨r5,b5,u5⟩ := h.three_inputs m.le 5 (by decide)
  obtain ⟨r3,b3,u3⟩ := h.three_inputs m.le 3 (by decide)
  have k := (h.good.w 2).1
  have l := (reads.odd (i:=1) h.ne h.good.w (by decide)).1
  refine ⟨r3-W.coeff 2*r5-W.coeff 1/ω*r6, A.valuation.map_sub_le
    (A.valuation.map_sub_le b3 (Six.times_bounded A.valuation k b5))
    (Six.times_bounded A.valuation l b6),?_⟩
  obtain ⟨a,b,d,_⟩ := slope_slots h.oct h.quart
  rw [shiftD,a,minorF,ite_eq_right (by decide),sub_zero,show (6:ℕ)%2=0 by decide,pow_zero,
    div_one,div_one] at u6
  rw [shiftD,b,minorF,ite_eq_right (by decide),sub_zero,show (5:ℕ)%2=1 by decide,pow_one] at u5
  rw [shiftD,d,minorF,ite_eq_left rfl,show (3:ℕ)%2=1 by decide,pow_one] at u3
  unfold adjustedH adjustedJ mixedP q
  linear_combination u3-W.coeff 2*u5-(W.coeff 1/ω)*u6

theorem Window.mixed_zero [CharZero (ResidueField A)] (m : 1<A.valuation (z^2*c))
    (tag : directionH (view A ω V) (view A ω W)=0)
    (hr : 1≤A.valuation (z^2*c*z))
    {α : K} (e : α*(adjustedJ W L/ω)=adjustedN V P/ω)
    (ha : 1≤A.valuation (z^2*c*z*α)) :
    joint_entry (view A ω V) (view A ω W) (view A ω P)=0 := by
  let q := z^2*c
  have p := (h.upper_small m.le).1
  have n := (h.pole_vanish m).2
  have mid : A.valuation (adjustedJ W L/ω/z)<1 := by
    have k : q*z*α*(adjustedJ W L/ω/z)=q*(adjustedN V P/ω) := by
      rw [←e]
      have hn := h.inv_ne
      field_simp
    rw [←k,map_mul] at n
    exact (le_mul_of_one_le_left zero_le ha).trans_lt n
  have pp : A.valuation (P.coeff 11/ω/z)<1 := by
    have k : q*z*(P.coeff 11/ω/z)=z^2*c*P.coeff 11/ω := by
      have hn := h.inv_ne
      unfold q
      field_simp
    rw [←k,map_mul] at p
    exact (le_mul_of_one_le_left zero_le hr).trans_lt p
  have y := (red_vanish h.h_read.1).mp (h.h_read.2.trans tag)
  obtain ⟨R,b,r⟩ := h.corrected m
  have d : (q*z)*(mixedP ω V W P + 2*(adjustedJ W L/ω/z-P.coeff 11/ω/z))=
      adjustedH V W/ω-z*R := by
    rw [r]
    have hn := h.inv_ne
    have b : z*(adjustedJ W L/ω/z-P.coeff 11/ω/z)=(adjustedJ W L-P.coeff 11)/ω := by
      rw [mul_sub,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn,sub_div]
    unfold q
    linear_combination 2*(z^2*c)*b
  have f := A.valuation.map_sub_lt y (coefficient_suppressed b h.tiny)
  rw [←d,map_mul] at f
  have t := (le_mul_of_one_le_left zero_le hr).trans_lt f
  have s := A.valuation.map_sub_lt mid pp
  have z0 : A.valuation (2*(adjustedJ W L/ω/z-P.coeff 11/ω/z))<1 := by
    rwa [map_mul,h.two,one_mul]
  have x := A.valuation.map_sub_lt t z0
  rw [add_sub_cancel_right] at x
  exact equal_read_zero h.read_mixed x

#print axioms Window.corrected
#print axioms Window.mixed_zero
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable {α β : K} {R : ℕ → CubicRow K}
variable (h : Window A ω T V W L P O t c s r z) (m : 1<A.valuation (z^2*c))
variable (side : ∀ i, low i → (R i).z=minorF ω L P i)
variable (near : ∀ i, low i → A.valuation (z^2*c*z*((R i).q-readP ω V P i))<1)

variable [CharZero (ResidueField A)]
include h m side near

theorem Window.large_count
    (pivot : Pivot A α β (adjustedH V W/ω) (adjustedJ W L/ω)
      (view A ω V) (view A ω W) (view A ω L) (view A ω P) R)
    (identityH : α*(adjustedH V W/ω)=P.coeff 11/ω)
    (identityJ : α*(adjustedJ W L/ω)=adjustedN V P/ω)
    (aux : ∀ D : IntermediateField ℚ (ResidueField A),
      BasisEntries (view A ω V) (view A ω W) (view A ω L) (view A ω P) D →
      view A ω V 3∈D → ∀ i, low i →
        red A (R i).m∈D ∧ red A (R i).n∈D ∧ red A (R i).e∈D)
    (tag : 24*directionH (view A ω V) (view A ω W)-
      15*firstK (view A ω V) (view A ω W)*directionL (view A ω V) (view A ω W)≠0) :
    two_extra (view A ω V) (view A ω W) (view A ω L) (view A ω P) := by
  let v := view A ω V
  let w := view A ω W
  let q := z^2*c
  have van := (h.pole_vanish m).1
  have b := pivot.link
  have nz : firstK v w≠0 ∨ directionL v w≠0 ∨ directionH v w≠0 := by
    by_contra! e
    obtain ⟨k,_,d⟩ := e
    apply tag
    change 24*directionH v w-15*firstK v w*directionL v w=0
    rw [k,d,mul_zero,mul_zero,zero_mul,sub_zero]
  have light (a : A.valuation α<1) (x : A.valuation (q*z*α)<1) :
      two_extra v w (view A ω L) (view A ω P) := by
    obtain ⟨_,r,s,t⟩ := h.align m b side near a x nz
    exact van.parallel r s t
  by_cases hd : directionH v w=0
  · have prod : firstK v w*directionL v w≠0 := by
      intro u
      apply tag
      change 24*directionH v w-15*firstK v w*directionL v w=0
      rw [hd,mul_assoc,u,mul_zero,mul_zero,sub_zero]
    have k : firstK v w≠0 := fun e => prod (by rw [e,zero_mul])
    have l : directionL v w≠0 := fun e => prod (by rw [e,mul_zero])
    rcases lt_or_ge (A.valuation (q*z)) 1 with tiny|big
    · rcases le_or_gt (A.valuation α) 1 with a|a
      · exact h.unit_multiplier m b side near a tiny k hd aux
      exact (reverse_impossible k l hd (h.at_infinity m b side a tiny)).elim
    rcases lt_or_ge (A.valuation (q*z*α)) 1 with t|t
    · have a : A.valuation α<1 := by
        rw [map_mul] at t
        exact (le_mul_of_one_le_left zero_le big).trans_lt t
      exact light a t
    exact van.joint hd (h.mixed_zero m hd big identityJ t)
  have ha := pivot.tiny hd
  have unit := val_unit h.h_read hd
  have g : A.valuation (q*α)<1 := by
    have r := (h.upper_small m.le).1
    rw [mul_div_assoc,←identityH,←mul_assoc,map_mul,unit,mul_one] at r
    exact r
  apply light ha
  rw [mul_right_comm]
  exact coefficient_suppressed h.tiny.le g

#print axioms Window.large_count
end

section

variable [CharZero K]

theorem original_products (x : AffineB.Labels K) (ω : K) :
    let w := origInput x
    let Y := AffineB.F x
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    w.x*(adjustedH V W/ω)=P.coeff 11/ω ∧
      w.x*(adjustedJ W L/ω)=adjustedN V P/ω := by
  intro w Y T V W L P
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have j : w.x*(adjustedJ W L/ω)=adjustedN V P/ω := by
    have a := high_eq_seven hy w
    have q : (secS Y w).coeff 7=0 := congrFun (original_rows x) 0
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
  exact ⟨p,j⟩

#print axioms original_products
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
