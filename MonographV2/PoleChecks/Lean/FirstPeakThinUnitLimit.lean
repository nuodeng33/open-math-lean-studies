import FirstPeakThinUnitRows
import FirstPeakThinTerminal

/-! A common scale for the reciprocal displacement, relative constant and eleventh prefix. Two low equations give the edge sizes. The third improves the size of the high odd product before any division by its image. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Quartic
variable {K : Type} [Field K] {A : ValuationSubring K}

theorem unweight {w u : K} {t : ResidueField A} (h : reads A w 1)
    (r : reads A (w*u) t) : reads A u t := by
  have l := r.1
  rw [map_mul,unit_read h one_ne_zero,one_mul] at l
  have y := r.2
  rw [red_mul h.1 l,h.2,one_mul] at y
  exact ⟨l,y⟩

theorem half [CharZero (ResidueField A)] {x : K} {y : ResidueField A}
    (h : reads A (2*x) (2*y)) : reads A x y := by
  have one : reads A 1 1 := ⟨(map_one _).le,red_one _⟩
  have two := one.twice
  rw [mul_one,mul_one] at two
  have l := h.1
  rw [map_mul,unit_read two two_ne_zero,one_mul] at l
  have y0 := h.2
  rw [red_mul two.1 l,two.2] at y0
  exact ⟨l,mul_left_cancel₀ two_ne_zero y0⟩

theorem visible (A : ValuationSubring K) {x q p : K} (xn : x≠0)
    (sx : A.valuation x<1) (sq : A.valuation q<1) (sp : A.valuation p<1) :
    ∃ M : K, M≠0 ∧ A.valuation M<1 ∧ A.valuation (x/M)≤1 ∧
      A.valuation (q/M)≤1 ∧ A.valuation (p/M)≤1 ∧
      (red A (x/M)≠0 ∨ red A (q/M)≠0 ∨ red A (p/M)≠0) := by
  let v := A.valuation
  let y : Fin 3 → K := ![x,q,p]
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => v (y j))
    Finset.univ_nonempty
  let M := y i
  have pos : 0<v M := (v.pos_iff.mpr xn).trans_le (m 0 (Finset.mem_univ _))
  have l (j : Fin 3) : v (y j/M)≤1 := by
    rw [map_div₀,div_le_one₀ pos]
    exact m _ (Finset.mem_univ _)
  have s (j : Fin 3) : v (y j)<1 := by fin_cases j;exact sx;exact sq;exact sp
  refine ⟨M,v.pos_iff.mp pos,s i,l 0,l 1,l 2,?_⟩
  have n : red A (y i/M)≠0 := by
    rw [show y i=M from rfl,div_self (v.pos_iff.mp pos),red_one]
    exact one_ne_zero
  have r (j : Fin 3) (d : red A (y j/M)≠0) :
      red A (x/M)≠0 ∨ red A (q/M)≠0 ∨ red A (p/M)≠0 := by
    fin_cases j
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr d)
  exact r i n

variable [CharZero (ResidueField A)]
    {o M x r z q g k l p j n h a3 a5 a6 a7 a11 : K}
    {X₀ Q G P : ResidueField A}
    (eq : Relations x r z q g k l p j n h a3 a5 a6 a7 a11)

structure Chart (A : ValuationSubring K) (o M x r z q g p j n a3 a5 a6 a7 a11 : K)
    (X₀ Q G P : ResidueField A) : Prop where
  sm : A.valuation M<1
  rx : reads A (x/M) X₀
  rq : reads A (q/M) Q
  rp : reads A (p/o/M) P
  rg : reads A (g/o) G
  rr : reads A (r/o/M) (X₀*G)
  rz : reads A (z/M/M) (2*X₀*Q)
  n0 : reads A (n/o) (-2*G/3)
  j0 : reads A (j/o) 0
  a : reads A (a3/o) (-4*G/3)
  b : A.valuation (a5/o)≤1
  c : A.valuation a6≤1
  d : A.valuation (a7/o)≤1
  e : reads A (a11/o) (-2*G/3)
  some : X₀≠0 ∨ Q≠0 ∨ P≠0

variable (s : Chart A o M x r z q g p j n a3 a5 a6 a7 a11 X₀ Q G P)

include s
omit [CharZero (ResidueField A)] in
theorem rz1 (mn : M≠0) : reads A (z/M) 0 := by
  have e := s.rz.mul (reads.of_lt s.sm)
  rwa [div_mul_cancel₀ _ mn,mul_zero] at e

include eq
omit [CharZero (ResidueField A)] in
theorem first_scale (mn : M≠0) :
    reads A (k/M) (3*X₀+2*Q) ∧
    reads A (l/o/M) (3*G*X₀+2*G*Q) ∧ reads A (h/o/M) 0 := by
  have u := rz1 s mn
  have a := ((triple s.rx).add s.rq.twice).sub (u.mul (reads.of_le s.c))
  have b := ((triple s.rr).add (s.rq.twice.mul s.rg)).sub (u.mul (reads.of_le s.b))
  have py := s.rp.mul (reads.of_lt s.sm)
  rw [div_mul_cancel₀ _ mn,mul_zero] at py
  have r0 := s.rr.mul (reads.of_lt s.sm)
  rw [div_mul_cancel₀ _ mn,mul_zero] at r0
  have d := ((s.rx.twice.twice.mul r0).add (s.rq.mul (s.j0.twice.sub py))).sub (u.mul s.a)
  refine ⟨?_,?_,?_⟩
  · rw [eq.e6]
    convert a using 1 <;> ring
  · rw [eq.e5]
    convert b using 1 <;> ring
  rw [eq.e3]
  convert d using 1 <;> ring

theorem impossible (mn : M≠0) (gn : G≠0)
    (response : reads A ((2*j+p)/o/M) 0) : False := by
  obtain ⟨k0,l0,_⟩ := first_scale eq s mn
  have u := rz1 s mn
  have j0 : reads A (j/o/M) (-P/2) := by
    apply half
    convert response.sub s.rp using 1 <;> ring
  have h0 := ((s.rx.twice.twice.mul s.rr).add
    (s.rq.mul (j0.twice.sub s.rp))).sub (s.rz.mul s.a)
  have wh : reads A (h/o/M/M) (4*X₀^2*G-2*P*Q+4*G*(2*X₀*Q)/3) := by
    rw [eq.e3]
    convert h0 using 1 <;> ring
  have b := (((((((k0.mul s.rg).add l0).sub j0).add s.rp).add (s.rq.mul s.n0)).sub
    (s.rx.twice.mul s.rg)).sub s.rr.twice).add (u.mul (reads.of_le s.d))
  have c := ((s.rz.mul s.e).sub (s.rq.mul s.rp)).add (s.rx.twice.mul s.rr)
  have seven := b.2.symm
  have eleven := c.2.symm
  rw [show k/M*(g/o)+l/o/M-j/o/M+p/o/M+q/M*(n/o)-2*(x/M)*(g/o)-
      2*(r/o/M)+z/M*(a7/o)=(k*g+l-j+p+q*n-2*x*g-2*r+z*a7)/o/M by ring,
      ←eq.e7,zero_div,zero_div,red_zero,zero_mul,add_zero] at seven
  rw [show z/M/M*(a11/o)-q/M*(p/o/M)+2*(x/M)*(r/o/M)=(z*a11-q*p+2*x*r)/o/M/M by ring,
    ←eq.e11,zero_div,zero_div,zero_div,red_zero] at eleven
  have prod : P*(-P/2)=(4*X₀^2*G-2*P*Q+4*G*(2*X₀*Q)/3)*(-2*G/3) := by
    rw [←(s.rp.mul j0).2,←(wh.mul s.n0).2]
    apply congrArg (red A)
    rw [show p/o/M*(j/o/M)=p*j/o/o/M/M by ring,eq.hu]
    ring
  have nz : X₀≠0 ∨ Q≠0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    rw [h1,h2] at seven
    exact ((s.some.resolve_left (not_not.mpr h1)).resolve_left (not_not.mpr h2))
      (by linear_combination 2*seven/3)
  refine no_outer (x:=X₀) (q:=Q) (z:=2*X₀*Q) (D:=G) (K:=3*X₀+2*Q)
    (L:=3*G*X₀+2*G*Q) (P:=P) (J:=-P/2) (N:=-2*G/3)
    (H:=4*X₀^2*G-2*P*Q+4*G*(2*X₀*Q)/3) ?_ gn
  exact ⟨nz,rfl,by ring,rfl,by ring,by ring,rfl,by linear_combination seven,
    by ring,by linear_combination eleven,prod⟩

#print axioms unweight
#print axioms half
#print axioms visible
#print axioms rz1
#print axioms first_scale
#print axioms impossible
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
