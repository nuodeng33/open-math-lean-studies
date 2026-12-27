import SecondPoleLinkPeakDirectionSLimits



/- Residual elimination at a single weighted scale. If a is nonzero
the two ratios d/a² are 1 and 10. The last three eliminated variables
c, b and r do not occur in the reduced seventh equation. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace SCorner

variable {K : Type} [Field K] [CharP K 31] {x : Fin 13→K}

theorem Principal.remainder (p : Principal x) :
    17*x 0^3*x 5^2+8*x 0^6+3*x 0^4*x 2+30*x 0^2*x 2^2+1*x 0^3*x 4+28*x 4^2+11*x 0*x 2*x 5^2+21*x 0*x 3*x 5^2+22*x 4*x 5^2+14*x 2^3+28*x 0*x 2*x 4+14*x 0*x 3*x 4+23*x 5*x 11=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  linear_combination 17*p.row7+27*p.row5+3*x 0*p.row6+(3*x 2+17*x 0^2)*p.row4+(-38*x 0^6-17*x 0^4*x 2-26*x 0^2*x 2^2-15*x 0^3*x 4-12*x 4^2-15*x 0*x 2*x 5^2-7*x 0*x 3*x 5^2-21*x 4*x 5^2-31*x 2^3-17*x 0^4*x 3-9*x 0^2*x 2*x 3-24*x 0*x 2*x 4-16*x 0*x 3*x 4-11*x 0*x 10-38*x 8-2*x 5*x 11-8*x 2*x 12-16*x 0^2*x 12)*h31

theorem Principal.reduce (p : Principal x) :
    x 4= -3*x 5^2 ∧ x 0*(x 3-11*x 0^2+2*x 2)=0 ∧ x 11= -12*x 5^3 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have a : (18:K)≠0 := cast31 (n:=18) (by decide)
  have b : (14:K)≠0 := cast31 (n:=14) (by decide)
  have f : x 4+3*x 5^2=0 := by
    apply mul_left_cancel₀ a
    linear_combination p.row8+x 5^2*h31
  have m : x 0*(x 3-11*x 0^2+2*x 2)=0 := by
    apply mul_left_cancel₀ b
    linear_combination p.row10-21*f+(-5*x 0^3+2*x 5^2)*h31
  refine ⟨by linear_combination f,m,?_⟩
  apply mul_left_cancel₀ a
  linear_combination p.row9-28*x 5*m-19*x 5*f+
    (-10*x 0^3*x 5+x 0*x 2*x 5+8*x 5^3)*h31

theorem Principal.nonzero_axis (p : Principal x) (q : Extra x) : x 0=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  obtain ⟨f,m,g⟩ := p.reduce
  by_contra a
  have e : x 3=11*x 0^2-2*x 2 := by
    linear_combination (mul_eq_zero.mp m).resolve_left a
  have r := p.row0
  rw [e] at r
  have d : -(x 0*((x 2-x 0^2)*(x 2-10*x 0^2)))=0 := by
    linear_combination r+(-74*x 0^5+23*x 0^3*x 2-2*x 0*x 2^2)*h31
  have pair := (mul_eq_zero.mp (neg_eq_zero.mp d)).resolve_left a
  have cases' : (x 2=x 0^2 ∧ x 3=9*x 0^2) ∨
      (x 2=10*x 0^2 ∧ x 3= -9*x 0^2) := by
    rcases mul_eq_zero.mp pair with t|t
    · exact .inl ⟨sub_eq_zero.mp t,by linear_combination e-2*t⟩
    exact .inr ⟨sub_eq_zero.mp t,by linear_combination e-2*t⟩
  have xnz : x 3≠0 := by
    have h9 : (9:K)≠0 := cast31 (n:=9) (by decide)
    rcases cases' with ⟨_,h⟩|⟨_,h⟩
    · rw [h]
      exact mul_ne_zero h9 (pow_ne_zero _ a)
    rw [h]
    exact mul_ne_zero (neg_ne_zero.mpr h9) (pow_ne_zero _ a)
  have g0 := (mul_eq_zero.mp q.pair).resolve_left xnz
  have t : x 5=0 := by
    have h : 12*x 5^3=0 := by linear_combination g-g0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (cast31 (n:=12) (by decide)))
  have f0 : x 4=0 := by rw [f,t];ring
  have h := p.remainder
  rw [t,f0] at h
  rcases cases' with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v] at h
    exact mul_ne_zero (cast31 (K:=K) (n:=55) (by decide)) (pow_ne_zero 6 a)
      (by linear_combination h)
  rw [u,v] at h
  exact mul_ne_zero (cast31 (K:=K) (n:=17038) (by decide)) (pow_ne_zero 6 a)
    (by linear_combination h)

theorem Principal.all_zero (p : Principal x) (q : Extra x) :
    ∀ i,0<weights i → x i=0 := by
  obtain ⟨f,_,g⟩ := p.reduce
  have a := p.nonzero_axis q
  have h := p.remainder
  rw [a,f,g] at h
  have k : 14*x 2^3-90*x 5^4=0 := by linear_combination h
  have t : x 5=0 := by
    by_contra nz
    have fg : x 11≠0 := by
      rw [g]
      exact mul_ne_zero (neg_ne_zero.mpr (cast31 (n:=12) (by decide))) (pow_ne_zero _ nz)
    have z := (mul_eq_zero.mp q.pair).resolve_right fg
    have e := q.last a z
    have fnz : x 4≠0 := by
      rw [f]
      exact mul_ne_zero (neg_ne_zero.mpr (cast31 (n:=3) (by decide))) (pow_ne_zero _ nz)
    have d := (mul_eq_zero.mp e).resolve_right fnz
    rw [f] at d
    have v : 8460288*x 5^4=0 := by linear_combination 14*d-103680*k
    exact mul_ne_zero (cast31 (n:=8460288) (by decide)) (pow_ne_zero 4 nz) v
  have d : x 2=0 := by
    rw [t] at k
    have u : 14*x 2^3=0 := by linear_combination k
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp u).resolve_left (cast31 (n:=14) (by decide)))
  have z := q.first a d
  have f0 : x 4=0 := by rw [f,t];ring
  have g0 : x 11=0 := by rw [g,t];ring
  have r := p.row4
  have b := p.row6
  have c := p.row5
  rw [a] at r b
  rw [a,t,d,f0] at c
  have r0 : x 12=0 := (mul_eq_zero.mp (show 26*x 12=0 by linear_combination r)).resolve_left
    (cast31 (n:=26) (by decide))
  have c0 : x 8=0 := (mul_eq_zero.mp (show 26*x 8=0 by linear_combination c)).resolve_left
    (cast31 (n:=26) (by decide))
  have b0 : x 10=0 := (mul_eq_zero.mp (show 23*x 10=0 by linear_combination b)).resolve_left
    (cast31 (n:=23) (by decide))
  intro i hi
  fin_cases i
  · exact a
  · exact absurd hi (by decide)
  · exact d
  · exact z
  · exact f0
  · exact t
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact c0
  · exact absurd hi (by decide)
  · exact b0
  · exact g0
  · exact r0

#print axioms Principal.remainder
#print axioms Principal.reduce
#print axioms Principal.nonzero_axis
#print axioms Principal.all_zero
end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Both s-pivot exceptional charts, including the one with an unbounded
u. No bound on u is needed after the elimination. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_iff hasPole)
open Endpoints
variable {K Γ : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    [CharP (ResidueField V.valuationSubring) 31]

set_option maxHeartbeats 620000 in
theorem Chart.no_s_bound (p : Chart V A L z 2 none 0) (hc : hasPole V (z 6)=false)
    (hb : picture V z 8=9) (hz : picture V z 6=0) (hd : picture V z 0=0)
    (hg : picture V z 9=0) (hr : picture V z 10=0) (ht : picture V z 3=0) : False := by
  have hx := p.zero_20 hd hg hb
  have a : V A<1 := p.md.prior 0 (by decide)
  have s : z 5=1 := p.md.one
  have w : z 7=1 := p.od.one
  have f : V (z 2)<1 := p.md.prior 1 (by decide)
  have d := (ground_iff V (p.bound 0 (by decide) (by decide))).mp (show ground V (z 0)=0 from hd)
  have x := (ground_iff V (p.bound 1 (by decide) (by decide))).mp (show ground V (z 1)=0 from hx)
  have t := (ground_iff V (p.bound 3 (by decide) (by decide))).mp (show ground V (z 3)=0 from ht)
  have g := (ground_iff V (p.bound 9 (by decide) (by decide))).mp (show ground V (z 9)=0 from hg)
  have r := (ground_iff V (p.bound 10 (by decide) (by decide))).mp (show ground V (z 10)=0 from hr)
  have bb := p.bound 8 (by decide) (by decide)
  have b := aligned_s V (z 8) bb hb
  have bc : V (z 6)≤1 := by simpa [hasPole] using hc
  rw [picture_c,hc] at hz
  have c := aligned_c V A (z 6) a ((ground_iff V bc).mp hz)
  let y := translated false A (clearVec 0 1 z)
  have h : SCorner.Equations y (z 8) := SCorner.equations A z s w (by
    rw [←show L=1 from p.tp];exact p.eq)
  have e : V (y 8)<1 := by
    change V (1*z 6-3*A/2)<1
    rw [one_mul];exact c
  have small (i : Fin 13) (q : 0<SCorner.weights i) : V (y i)<1 := by
    fin_cases i
    · exact a
    · exact absurd q (by decide)
    · exact d
    · exact x
    · exact f
    · exact t
    · exact absurd q (by decide)
    · exact absurd q (by decide)
    · exact e
    · exact absurd q (by decide)
    · exact b
    · exact g
    · exact r
  have bound (i : Fin 13) : V (y i)≤1 := by
    fin_cases i
    · exact (small 0 (by decide)).le
    · change V (y 1)≤1
      rw [h.l,map_one]
    · exact (small 2 (by decide)).le
    · exact (small 3 (by decide)).le
    · exact (small 4 (by decide)).le
    · exact (small 5 (by decide)).le
    · change V (y 6)≤1
      rw [h.u,map_zero];exact zero_le
    · change V (y 7)≤1
      rw [h.s,map_one]
    · exact (small 8 (by decide)).le
    · change V (y 9)≤1
      rw [h.w,map_one]
    · exact (small 10 (by decide)).le
    · exact (small 11 (by decide)).le
    · exact (small 12 (by decide)).le
  obtain ⟨u⟩ := scale_positive V SCorner.weights y bound small ⟨0,by decide,p.a0⟩
  let B : V.valuationSubring := ⟨z 8,bb⟩
  have mark : Leads u 0 (z 8) 9 :=
    ⟨B,by rw [pow_zero,one_mul],(ground_lift V B).symm.trans hb⟩
  exact u.null ((h.principal u).all_zero (h.extra u mark))

#print axioms Chart.no_s_bound

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


