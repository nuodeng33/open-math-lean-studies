import FirstPoleWideFront
import FirstPoleWideRowThree
import FirstPoleWideMixedB
import FirstPoleWideProduct

/-! The principal directions for a small constant ratio. Keep the original ninth row to test a nonzero quadratic residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.reduced_shift : A.valuation (z*r/ω)≤1 := by
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr h.linear

theorem Window.tiny_cube (m : A.valuation (z^2*c)<1)
    (i : ℕ) (hi : low i) :
    reads A (cut V i (Peak.Wide.cube W 1 (z*s) (z*r))/ω^(i%2)) 0 := by
  have one : A.valuation (1:K)≤1 := (map_one _).le
  obtain ⟨b,d⟩ := h.good.wide h.small.le h.tiny.le one h.shift h.linear
  have x := rescale_le h.ne (bounded_cut _ _ _ _ i h.good.v0 b)
  have y := rescale_le h.ne (bounded_cut _ _ _ _ i h.good.v0 d)
  have l := (reads.of_lt h.tiny).mul (reads.of_le x)
  have n := (reads.of_lt m).mul (reads.of_le y)
  rw [h.normalized i (by unfold low at hi;omega),add_div,mul_div_assoc z,
    mul_div_assoc (z^2*c)]
  simpa only [zero_mul,zero_add] using l.add n

theorem Window.tiny_product [CharZero (ResidueField A)]
    (m : A.valuation (z^2*c)<1) : red A (z*s)*red A (z*r/ω)=0 := by
  have p := reads.odd (i:=11) h.ne h.good.p (by decide)
  have a := (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).1
  have d : A.valuation (e11 V W P O z (z*s)/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr a
  have w := (((reads.of_lt h.tiny).mul (reads.of_le d)).sub ((reads.of_lt m).mul p))
  have e := (w.add ((reads.of_le h.shift).twice.mul (reads.of_le h.reduced_shift))).2
  have eq : z*(e11 V W P O z (z*s)/ω)-z^2*c*(P.coeff 11/ω)+2*(z*s)*(z*r/ω)=0 := by
    have q := (h.top.normalized h.inv).1
    linear_combination -q/ω
  rw [eq,red_zero] at e
  simp only [zero_mul,sub_zero,zero_add] at e
  rw [mul_assoc] at e
  exact (mul_eq_zero.mp e.symm).resolve_left two_ne_zero

theorem Window.tiny_direction [CharZero (ResidueField A)] (m : A.valuation (z^2*c)<1) :
    let v := view A ω V
    let w := view A ω W
    let x := red A (z*s)
    let y := red A (z*r/ω)
    firstK v w=3*x ∧ directionL v w=3*y ∧ directionH v w=0 ∧
      firstK v w*directionL v w=0 := by
  intro v w x y
  obtain ⟨_,r6,r5,r3⟩ := Peak.Wide.cube_slots h.oct h.quart 1 (z*s) (z*r)
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have d := reads.odd (i:=3) h.ne h.good.v0 (by decide)
  have u := reads.of_le h.shift
  have t0 := reads.of_le h.reduced_shift
  have eq6 : firstK v w=3*x := by
    have r := h.tiny_cube m 6 (by decide)
    rw [r6,show (6:ℕ)%2=0 from rfl,pow_zero,div_one,one_pow,one_mul,one_mul] at r
    exact (sub_eq_zero.mp (((triple u).sub (a.sub k.twice)).2.symm.trans r.2)).symm
  have eq5 : directionL v w=3*y := by
    have r := h.tiny_cube m 5 (by decide)
    rw [r5,show (5:ℕ)%2=1 from rfl,pow_one,one_pow,one_mul,one_mul,
      sub_div,sub_div,mul_div_assoc,mul_div_assoc (2:K)] at r
    exact (sub_eq_zero.mp (((triple t0).sub (b.sub l.twice)).2.symm.trans r.2)).symm
  have xy : x*y=0 := h.tiny_product m
  have eq3 : 2*w 2*w 1-v 3+3*(x*w 1+y*w 2)+4*x*y=0 := by
    have row3 := h.tiny_cube m 3 (by decide)
    rw [r3,show (3:ℕ)%2=1 from rfl,pow_one] at row3
    have q := (((k.twice.mul l).sub d).add (triple ((u.mul l).add (t0.mul k)))).add
      (((natural (A:=A) 4).mul u).mul t0)
    have f : reads A ((2*W.coeff 2*W.coeff 1-V.coeff 3+3*(z*s*W.coeff 1+z*r*W.coeff 2)+
        4*(z*s)*(z*r))/ω) (2*w 2*w 1-v 3+3*(x*w 1+y*w 2)+4*x*y) := by
      convert q using 1
      ring
    simp only [one_pow,one_mul,mul_one] at row3
    exact f.2.symm.trans row3.2
  refine ⟨eq6,eq5,?_,?_⟩
  · unfold firstK at eq6
    unfold directionL at eq5
    unfold directionH
    linear_combination -eq3-w 1*eq6-w 2*eq5+4*xy
  rw [eq5,eq6]
  linear_combination 9*xy

#print axioms Window.tiny_cube
#print axioms Window.tiny_product
#print axioms Window.tiny_direction
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.small_fifth (m : A.valuation (z^2*c)<1)
    (x : red A (z*s)≠0) (y : red A (z*r/ω)=0) (l : view A ω W 1=0) :
    view A ω L 5=0 := by
  have hc : A.valuation (z*c)≤1 := by
    have e := ((h.top.scaled z).products (h.good.scaled h.tiny.le)
      (by rw [h.inv,map_one]) h.shift h.linear h.small.le h.two).2.1
    rwa [map_mul,val_unit (reads.of_le h.shift) x,mul_one] at e
  have b := (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).2.2
  have bound : A.valuation (e9 T V W P O z (z*s) (z*r)/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr b
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have p := reads.odd (i:=11) h.ne h.good.p (by decide)
  have k := reads.odd (i:=1) h.ne h.good.w (by decide)
  have u := reads.of_le h.shift
  have t0 := reads.of_le h.reduced_shift
  have z0 := (reads.of_lt h.tiny).mul (reads.of_le bound)
  have u0 := (reads.of_le hc).twice.mul t0
  have v0 := ((reads.of_lt m).mul a).mul p
  have w0 := (k.mul u).mul u
  have r0 := (a.twice.mul u).mul t0
  have e := (((z0.add u0).sub v0).sub w0).add r0
  simp only [l,y,zero_mul,mul_zero,zero_add,sub_zero] at e
  have zero : reads A (L.coeff 5/ω) 0 := by
    have row := (h.top.normalized h.inv).2.2
    convert e using 1
    linear_combination row/ω
  exact (reads.odd (i:=5) h.ne h.good.l (by decide)).2.symm.trans zero.2

omit h in
theorem split_odd {E : Type} [Field E] [CharZero E] {v w : ℕ → E}
    (a : 3*v 5+2*w 1=0) (b : directionL v w=0) : v 5=0 ∧ w 1=0 := by
  unfold directionL at b
  constructor
  · linear_combination (a+b)/4
  linear_combination (a-3*b)/8

#print axioms Window.small_fifth
#print axioms split_odd
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
