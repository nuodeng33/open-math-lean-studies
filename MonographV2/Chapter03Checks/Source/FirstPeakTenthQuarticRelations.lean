import FirstPeakTenthQuarticHigh
import SixthBranchFreeSection

/-! Eliminate the relative constant at the reciprocal limit. Only invertible scalar multipliers are cancelled. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {R : Type} [CommRing R]
structure Good (d : Division R) : Prop where
  hv : Centered d.V 8
  hw : Centered d.W 4
  ht : Centered d.T 12
  hl : d.L.natDegree≤6
  hf : d.L.coeff 6=d.F
  hg : d.L.coeff 5=d.G
  hp : (pOf d.Y d.T).coeff 11=d.P

theorem sound [Nontrivial R] [Algebra ℚ R] {Y : R[X]} (h : Centered Y 32) (w : RowInput R) (p : R) :
    Good (trial Y w p) := by
  have q := prefix_ok h w p
  refine ⟨v_top h q.cent,w_top h q.cent,q.cent,?_,q.L6,q.L5,q.P11⟩
  exact degree_drop_of_coeff (show (lOf Y (prefixT Y w p)).natDegree≤7 from
    Nat.le_of_lt_succ (l_bound h q.cent)) q.L7 (by decide)

variable {d : Division R} {a b : R} (g : Good d)
include g

theorem nonzero_constant (unit : IsUnit b) (eq : assemble d 0 a b=0) (two : IsUnit (2:R)) :
    d.s=0 ∧ d.r=0 ∧ d.P=0 ∧
      a*(d.A-2*d.k)=2*b*d.F ∧ a*(d.B-2*d.l)=2*b*d.G ∧ a*d.H=2*b*d.J ∧
      a*((d.A-2*d.k)*d.G+(d.B-2*d.l)*d.F-d.J)+b*d.N=0 := by
  have ss : a*0*level d 0 10+2*b*d.s=0 := congrFun eq 1
  have rr : a*0*nine d 0+2*b*d.r=0 := congrFun eq 2
  simp only [mul_zero,zero_mul,zero_add] at ss rr
  have s := (two.mul unit).mul_left_cancel (ss.trans (mul_zero _).symm)
  have r := (two.mul unit).mul_left_cancel (rr.trans (mul_zero _).symm)
  obtain ⟨h11,_,h7⟩ := reduced_high d g.hv g.hw g.ht g.hl g.hf g.hg g.hp r
  have p : a*level d 0 11-b*d.P=0 := congrFun eq 0
  rw [h11,mul_zero,zero_sub,neg_eq_zero] at p
  have p0 := unit.mul_left_cancel (p.trans (mul_zero _).symm)
  have f : low d 0 a b (3*d.s-(d.A-2*d.k)) 6=0 := congrFun eq 5
  have l : low d 0 a b (3*d.r-(d.B-2*d.l)) 5=0 := congrFun eq 6
  have u : low d 0 a b ((2*d.k*d.l-d.V.coeff 3)+3*(d.s*d.l+d.r*d.k)+4*d.s*d.r) 3=0 :=
    congrFun eq 7
  simp only [low,s,r,p0,zero_mul,mul_zero,add_zero,sub_zero,ite_self,g.hf,g.hg] at f l u
  have j : a*seven d 0+b*d.N=0 := congrFun eq 3
  rw [h7,s,p0] at j
  have hH : d.H=d.V.coeff 3-d.A*d.l-d.B*d.k+2*d.k*d.l := rfl
  refine ⟨s,r,p0,by linear_combination f,by linear_combination l,?_,by linear_combination j⟩
  rw [hH,Division.J]
  linear_combination u-d.l*f-d.k*l

theorem zero_constant (eq : assemble d 0 1 0=0) (us : IsUnit d.s) (two : IsUnit (2:R)) :
    3*d.s=d.A-2*d.k ∧ d.r=0 ∧ d.B-2*d.l=0 ∧ d.G= -d.l*d.s^2 ∧ d.J-d.P=d.s*d.G := by
  have f : low d 0 1 0 (3*d.s-(d.A-2*d.k)) 6=0 := congrFun eq 5
  have l : low d 0 1 0 (3*d.r-(d.B-2*d.l)) 5=0 := congrFun eq 6
  have p : 1*level d 0 11-0*d.P=0 := congrFun eq 0
  rw [eleven d g.hv g.hw g.ht g.hl g.hp,one_mul,zero_mul,sub_zero] at p
  have r := (two.mul us).mul_left_cancel (p.trans (mul_zero _).symm)
  simp only [low,r,zero_mul,one_mul,add_zero] at f l
  have a : 3*d.s=d.A-2*d.k := by linear_combination -f
  have b : d.B-2*d.l=0 := by linear_combination l
  obtain ⟨_,h9,h7⟩ := reduced_high d g.hv g.hw g.ht g.hl g.hf g.hg g.hp r
  have c : d.s*nine d 0-d.r*level d 0 10=0 := congrFun eq 4
  rw [r,zero_mul,sub_zero] at c
  have v := us.mul_left_cancel (c.trans (mul_zero _).symm)
  have j : 1*seven d 0+0*d.N=0 := congrFun eq 3
  rw [h7,b,←a] at j
  exact ⟨a,r,b,by linear_combination h9-v,by linear_combination -j⟩

omit g in
theorem zero_s (eq : assemble d 0 1 0=0) : 3*d.s=d.A-2*d.k := by
  have f : low d 0 1 0 (3*d.s-(d.A-2*d.k)) 6=0 := congrFun eq 5
  simp only [low,zero_mul,one_mul,add_zero] at f
  linear_combination -f

#print axioms sound
#print axioms nonzero_constant
#print axioms zero_constant
#print axioms zero_s
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
