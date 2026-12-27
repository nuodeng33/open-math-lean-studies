import FirstPoleEvenLabels

/-! A coefficient calculation over the residue field. The inputs are
the even and odd parts after removing the odd factor X. The two
identities are ordinary polynomial identities. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {E : Type} [Field E]

namespace PairRows

theorem slot1 (a b : E[X]) :
    (a*b).coeff 1=a.coeff 0*b.coeff 1+a.coeff 1*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot2 (a b : E[X]) :
    (a*b).coeff 2=a.coeff 0*b.coeff 2+a.coeff 1*b.coeff 1+a.coeff 2*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot3 (a b : E[X]) :
    (a*b).coeff 3=a.coeff 0*b.coeff 3+a.coeff 1*b.coeff 2+a.coeff 2*b.coeff 1+a.coeff 3*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot4 (a b : E[X]) :
    (a*b).coeff 4=a.coeff 0*b.coeff 4+a.coeff 1*b.coeff 3+a.coeff 2*b.coeff 2+a.coeff 3*b.coeff 1+a.coeff 4*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

theorem slot5 (a b : E[X]) :
    (a*b).coeff 5=a.coeff 0*b.coeff 5+a.coeff 1*b.coeff 4+a.coeff 2*b.coeff 3+a.coeff 3*b.coeff 2+a.coeff 4*b.coeff 1+a.coeff 5*b.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

structure Frame (E : Type) [Field E] where
  q : E[X]
  h : E[X]
  g : E[X]
  f : E[X]
  b : E[X]
  r : E[X]
  u : E[X]
  v : E[X]
  s : E[X]
  t : E[X]
  g2 : g.coeff 2=1
  b4 : b.coeff 4=1
  dq : q.natDegree≤3
  dh : h.natDegree≤2
  dg : g.natDegree≤2
  df : f.natDegree≤0
  db : b.natDegree≤4
  dr : r.natDegree≤2
  du : u.natDegree≤1
  dv : v.natDegree≤1
  ds : s.natDegree≤2
  dt : t.natDegree≤0
  even : q*g=s+b*u
  odd : h*g+q*f=t+r*u+b*v

namespace Frame
variable (z : Frame E)

theorem u_one :
    z.q.coeff 3=z.u.coeff 1 := by
  have h := congrArg (fun F : E[X] => F.coeff 5) z.even
  simp only [coeff_add,
    slot5,
    z.g2,
    z.b4,
    coeff_eq_zero_above z.dq (by decide : 3 < 4),
    coeff_eq_zero_above z.dq (by decide : 3 < 5),
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.dg (by decide : 2 < 4),
    coeff_eq_zero_above z.dg (by decide : 2 < 5),
    coeff_eq_zero_above z.db (by decide : 4 < 5),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 4),
    coeff_eq_zero_above z.du (by decide : 1 < 5),
    coeff_eq_zero_above z.ds (by decide : 2 < 5),
    zero_mul,
    mul_zero,
    zero_add,
    add_zero,
    mul_one,
    one_mul] at h
  exact h

theorem u_zero :
    z.q.coeff 2+z.q.coeff 3*z.g.coeff 1=z.b.coeff 3*z.u.coeff 1+z.u.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 4) z.even
  simp only [coeff_add,
    slot4,
    z.g2,
    z.b4,
    coeff_eq_zero_above z.dq (by decide : 3 < 4),
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.dg (by decide : 2 < 4),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 4),
    coeff_eq_zero_above z.ds (by decide : 2 < 4),
    zero_mul,
    mul_zero,
    zero_add,
    add_zero,
    mul_one,
    one_mul] at h
  exact h

theorem v_one :
    0=z.v.coeff 1 := by
  have h := congrArg (fun F : E[X] => F.coeff 5) z.odd
  simp only [coeff_add,
    slot5,
    z.g2,
    z.b4,
    coeff_eq_zero_above z.dq (by decide : 3 < 4),
    coeff_eq_zero_above z.dq (by decide : 3 < 5),
    coeff_eq_zero_above z.dh (by decide : 2 < 3),
    coeff_eq_zero_above z.dh (by decide : 2 < 4),
    coeff_eq_zero_above z.dh (by decide : 2 < 5),
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.dg (by decide : 2 < 4),
    coeff_eq_zero_above z.dg (by decide : 2 < 5),
    coeff_eq_zero_above z.df (by decide : 0 < 1),
    coeff_eq_zero_above z.df (by decide : 0 < 2),
    coeff_eq_zero_above z.df (by decide : 0 < 3),
    coeff_eq_zero_above z.df (by decide : 0 < 4),
    coeff_eq_zero_above z.df (by decide : 0 < 5),
    coeff_eq_zero_above z.db (by decide : 4 < 5),
    coeff_eq_zero_above z.dr (by decide : 2 < 3),
    coeff_eq_zero_above z.dr (by decide : 2 < 4),
    coeff_eq_zero_above z.dr (by decide : 2 < 5),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 4),
    coeff_eq_zero_above z.du (by decide : 1 < 5),
    coeff_eq_zero_above z.dv (by decide : 1 < 2),
    coeff_eq_zero_above z.dv (by decide : 1 < 3),
    coeff_eq_zero_above z.dv (by decide : 1 < 4),
    coeff_eq_zero_above z.dv (by decide : 1 < 5),
    coeff_eq_zero_above z.dt (by decide : 0 < 5),
    zero_mul,
    mul_zero,
    zero_add,
    add_zero,
    mul_one,
    one_mul] at h
  exact h

theorem v_zero :
    z.h.coeff 2=z.v.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 4) z.odd
  simp only [coeff_add,
    slot4,
    z.g2,
    z.b4,
    coeff_eq_zero_above z.dq (by decide : 3 < 4),
    coeff_eq_zero_above z.dh (by decide : 2 < 3),
    coeff_eq_zero_above z.dh (by decide : 2 < 4),
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.dg (by decide : 2 < 4),
    coeff_eq_zero_above z.df (by decide : 0 < 1),
    coeff_eq_zero_above z.df (by decide : 0 < 2),
    coeff_eq_zero_above z.df (by decide : 0 < 3),
    coeff_eq_zero_above z.df (by decide : 0 < 4),
    coeff_eq_zero_above z.dr (by decide : 2 < 3),
    coeff_eq_zero_above z.dr (by decide : 2 < 4),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 4),
    coeff_eq_zero_above z.dv (by decide : 1 < 2),
    coeff_eq_zero_above z.dv (by decide : 1 < 3),
    coeff_eq_zero_above z.dv (by decide : 1 < 4),
    coeff_eq_zero_above z.dt (by decide : 0 < 4),
    ←z.v_one,
    zero_mul,
    mul_zero,
    zero_add,
    add_zero,
    mul_one,
    one_mul] at h
  exact h

theorem next_odd :
    z.h.coeff 1+z.h.coeff 2*z.g.coeff 1+z.q.coeff 3*z.f.coeff 0=z.r.coeff 2*z.u.coeff 1+z.b.coeff 3*z.v.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 3) z.odd
  simp only [coeff_add,
    slot3,
    z.g2,
    coeff_eq_zero_above z.dh (by decide : 2 < 3),
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.df (by decide : 0 < 1),
    coeff_eq_zero_above z.df (by decide : 0 < 2),
    coeff_eq_zero_above z.df (by decide : 0 < 3),
    coeff_eq_zero_above z.dr (by decide : 2 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.dv (by decide : 1 < 2),
    coeff_eq_zero_above z.dv (by decide : 1 < 3),
    coeff_eq_zero_above z.dt (by decide : 0 < 3),
    ←z.v_one,
    zero_mul,
    mul_zero,
    zero_add,
    add_zero,
    mul_one] at h
  exact h

theorem next_even :
    z.q.coeff 1+z.q.coeff 2*z.g.coeff 1+z.q.coeff 3*z.g.coeff 0=z.b.coeff 2*z.u.coeff 1+z.b.coeff 3*z.u.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 3) z.even
  simp only [coeff_add,
    slot3,
    z.g2,
    coeff_eq_zero_above z.dg (by decide : 2 < 3),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 3),
    coeff_eq_zero_above z.ds (by decide : 2 < 3),
    mul_zero,
    zero_add,
    add_zero,
    mul_one] at h
  exact h

theorem last_two :
    z.h.coeff 0+z.h.coeff 1*z.g.coeff 1+z.h.coeff 2*z.g.coeff 0+z.q.coeff 2*z.f.coeff 0=z.r.coeff 1*z.u.coeff 1+z.r.coeff 2*z.u.coeff 0+z.b.coeff 2*z.v.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 2) z.odd
  simp only [coeff_add,
    slot2,
    z.g2,
    coeff_eq_zero_above z.df (by decide : 0 < 1),
    coeff_eq_zero_above z.df (by decide : 0 < 2),
    coeff_eq_zero_above z.du (by decide : 1 < 2),
    coeff_eq_zero_above z.dv (by decide : 1 < 2),
    coeff_eq_zero_above z.dt (by decide : 0 < 2),
    ←z.v_one,
    mul_zero,
    zero_add,
    add_zero,
    mul_one] at h
  exact h

theorem last_one :
    z.h.coeff 0*z.g.coeff 1+z.h.coeff 1*z.g.coeff 0+z.q.coeff 1*z.f.coeff 0=z.r.coeff 0*z.u.coeff 1+z.r.coeff 1*z.u.coeff 0+z.b.coeff 1*z.v.coeff 0 := by
  have h := congrArg (fun F : E[X] => F.coeff 1) z.odd
  simp only [coeff_add,
    slot1,
    coeff_eq_zero_above z.df (by decide : 0 < 1),
    coeff_eq_zero_above z.dt (by decide : 0 < 1),
    ←z.v_one,
    mul_zero,
    zero_add] at h
  exact h

#print axioms u_one
#print axioms v_zero
#print axioms next_odd
#print axioms last_one
end Frame
end PairRows
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
