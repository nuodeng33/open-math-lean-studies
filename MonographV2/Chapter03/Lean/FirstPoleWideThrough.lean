import FirstPoleWideThin

/-! A nonzero normalized linear displacement determines the leading terms of the independent shifts in rows eleven, ten and nine. -/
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

theorem Window.scaled_eleven :
    2*s*(z*r/ω)=z*c*(P.coeff 11/ω)-e11 V W P O z (z*s)/ω := by
  have nz : z≠0 := left_ne_zero_of_mul_eq_one h.inv
  apply mul_left_cancel₀ nz
  have eq := (h.top.normalized h.inv).1
  linear_combination -eq/ω

theorem Window.vertical_bounds (y : red A (z*r/ω)≠0) :
    A.valuation (z*c)≤1 ∧ A.valuation s≤1 := by
  have d : A.valuation (z*r/ω)=1 := val_unit (reads.of_le h.reduced_shift) y
  have dv {b : K} (u : A.valuation b≤A.valuation ω) : A.valuation (b/ω)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.ne))).mpr u
  have c0 : A.valuation (z*c)≤1 := by
    have e := dv ((h.top.scaled z).products (h.good.scaled h.tiny.le)
      (by rw [h.inv,map_one]) h.shift h.linear h.small.le h.two).2.2
    rwa [mul_div_assoc,map_mul,d,mul_one] at e
  have t0 := dv (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).1
  have p : A.valuation (P.coeff 11/ω)≤1 := dv ((h.good.p 11).2 (by decide))
  have b := A.valuation.map_sub_le (Six.times_bounded A.valuation c0 p) t0
  rw [←h.scaled_eleven,map_mul,d,mul_one,map_mul,h.two,one_mul] at b
  exact ⟨c0,b⟩

theorem Window.vertical_sixth (m : A.valuation (z^2*c)<1)
    (y : red A (z*r/ω)≠0) : view A ω L 6=0 := by
  have zs : A.valuation (z*s)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (h.vertical_bounds y).2).trans_lt h.tiny
  have zr := h.linear.trans_lt h.small
  have e := (h.good.upper_errors h.small.le h.tiny.le h.shift h.linear).2.1
  have a := (reads.of_lt h.tiny).mul (reads.of_le e)
  have b := (reads.of_lt m).twice.mul (reads.of_le (h.vertical_bounds y).2)
  have d := (reads.of_lt zr).mul (reads.of_lt zr)
  have f := ((reads.even (i:=2) h.good.w (by decide)).mul (reads.of_lt zs)).mul (reads.of_lt zs)
  have i := ((a.add b).add d).sub f
  simp only [zero_mul,mul_zero,zero_add,sub_zero] at i
  have t : reads A (L.coeff 6) 0 := by
    convert i using 1
    linear_combination (h.top.normalized h.inv).2.1
  exact (reads.even (i:=6) h.good.l (by decide)).2.symm.trans t.2

#print axioms Window.scaled_eleven
#print axioms Window.vertical_bounds
#print axioms Window.vertical_sixth
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.vertical_ninth (m : A.valuation (z^2*c)<1)
    (x : red A (z*s)=0) (y : red A (z*r/ω)≠0) :
    view A ω L 5=2*red A (z*c)*red A (z*r/ω) := by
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
  have u0 := (reads.of_le (h.vertical_bounds y).1).twice.mul t0
  have v0 := ((reads.of_lt m).mul a).mul p
  have w0 := (k.mul u).mul u
  have r0 := (a.twice.mul u).mul t0
  have e := (((z0.add u0).sub v0).sub w0).add r0
  simp only [x,zero_mul,mul_zero,zero_add,sub_zero,add_zero] at e
  have row : reads A (L.coeff 5/ω) (2*red A (z*c)*red A (z*r/ω)) := by
    convert e using 1
    linear_combination (h.top.normalized h.inv).2.2/ω
  exact (reads.odd (i:=5) h.ne h.good.l (by decide)).2.symm.trans row.2

theorem Window.vertical_eleven (x : red A (z*s)=0) (y : red A (z*r/ω)≠0) :
    let v := view A ω V
    let p := view A ω P
    2*red A s*red A (z*r/ω)=red A (z*c)*p 11-directionN v p := by
  intro v p
  obtain ⟨hc,hs⟩ := h.vertical_bounds y
  have p0 := reads.odd (i:=11) h.ne h.good.p (by decide)
  have a0 := reads.odd (i:=11) h.ne h.good.o (by decide)
  have k0 := reads.even (i:=2) h.good.w (by decide)
  have j := (((reads.of_lt h.tiny).mul a0).add h.n_read).add
    (((reads.of_le h.shift).mul p0).mul k0)
  simp only [x,zero_mul,zero_add,add_zero] at j
  have e : reads A (e11 V W P O z (z*s)/ω) (directionN v p) := by
    convert j using 1
    unfold e11 adjustedN
    ring
  have r := ((reads.of_le hs).twice.mul (reads.of_le h.reduced_shift)).2
  rw [h.scaled_eleven] at r
  exact r.symm.trans (((reads.of_le hc).mul p0).sub e).2

#print axioms Window.vertical_ninth
#print axioms Window.vertical_eleven
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
