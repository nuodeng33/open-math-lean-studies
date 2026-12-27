import FirstPeakOcticMidPrepare
import FirstPeakOcticJetOrientation

/-! When the mixed head survives and the second projective ratio is a unit, the two high coordinates are integral. The proof reads the denominator of the free constant from the active odd direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)

variable {K : Type} [Field K] {A : ValuationSubring K} {w : Point K}
def zeroU (w : Point K) := {w with u:=0}

theorem read_H (i : Integral A (clip w)) :
    let t := reduce A (clip w)
    reads A (Residual.H w.a w.b w.n) (Residual.H t.a t.b t.n) := by
  have x : reads A (A.subtype 120) (residue A 120) := read_scalar _
  rw [map_ofNat,map_ofNat] at x
  exact ((x.mul (reads.of_le i.ia)).mul (reads.of_le i.ib)).add (reads.of_le i.iN)

theorem read_bound {i : Fin 14} (k : Integral A w) :
    A.valuation (Primary.eval w i.val)≤1 := by
  have e : A.valuation (A.subtype (Primary.eval (integralPoint w k) i.val))≤1 :=
    (A.valuation_le_one_iff _).mpr (Primary.eval (integralPoint w k) i.val).property
  rw [Primary.eval_map _ _ i,Jet.up] at e
  exact e

theorem read_high (k : Integral A w)
    (u : ∀ i : Fin 14, Primary.highOrder i → A.valuation (Primary.eval w i.val)<1) :
    Primary.High (reduce A w) := by
  intro i hi
  have e : residue A (Primary.eval (integralPoint w k) i.val)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [Primary.eval_map _ _ i,Jet.up]
    exact u i hi
  rwa [Primary.eval_map _ _ i,Jet.down] at e

theorem lift_high (i : Integral A (clip w))
    (h : w.v=w.x*Residual.H w.a w.b w.n)
    (u : A.valuation w.x≤1 → ∀ i : Fin 14, Primary.highOrder i →
      A.valuation (Primary.eval w i.val)<1) (v54 : A.valuation 54=1)
    (c : red A w.c=1) (f : red A w.g≠0 ∨ red A w.f≠0)
    (m : Residual.H (red A w.a) (red A w.b) (red A w.n)≠0) :
    Integral A w ∧ Primary.High (reduce A w) := by
  let v := A.valuation
  have r : v (Residual.H w.a w.b w.n)=1 := unit_read (read_H i) m
  have ix : v w.x≤1 := by
    have j : v w.v≤1 := i.iv
    rwa [h,map_mul,r,mul_one] at j
  have b : Integral A (zeroU w) := ⟨ix,i.it,i.ic,i.iv,
    by change v 0≤1;rw [map_zero];exact zero_le,i.ia,i.iF,i.iS,i.ib,i.ig,i.ir,i.iN,i.iP,i.iQ,i.iL,i.iZ⟩
  have ic : v w.c=1 := unit_read (reads.of_le i.ic) (by change red A w.c≠0;rw [c];exact one_ne_zero)
  have iu : v w.u≤1 := by
    rcases f with g|f
    · have j : v w.g=1 := unit_read (reads.of_le i.ig) g
      have s : v (Primary.row2 w-Primary.row2 (zeroU w))≤1 :=
        v.map_sub_le (u ix 2 (by unfold Primary.highOrder;decide)).le (read_bound (i:=2) b)
      rw [show Primary.row2 w-Primary.row2 (zeroU w)=54*w.c*w.g*w.u by
        simp only [Primary.row2,zeroU];ring,map_mul,map_mul,map_mul,v54,ic,j,one_mul,one_mul,one_mul] at s
      exact s
    have j : v w.f=1 := unit_read (reads.of_le i.iF) f
    have s : v (Primary.row1 w-Primary.row1 (zeroU w))≤1 :=
      v.map_sub_le (u ix 1 (by unfold Primary.highOrder;decide)).le (read_bound (i:=1) b)
    rw [show Primary.row1 w-Primary.row1 (zeroU w)=54*w.c*w.f*w.u by
      simp only [Primary.row1,zeroU];ring,map_mul,map_mul,map_mul,v54,ic,j,one_mul,one_mul,one_mul] at s
    exact s
  have z : Integral A w :=
    ⟨ix,i.it,i.ic,i.iv,iu,i.ia,i.iF,i.iS,i.ib,i.ig,i.ir,i.iN,i.iP,i.iQ,i.iL,i.iZ⟩
  exact ⟨z,read_high z (u ix)⟩

variable [CharZero K] {d : Gauge K} {y : K[X]} {z : RowInput K}
omit [CharZero K] in
theorem top_product (d : Gauge K) (y : K[X]) (z : RowInput K) :
    let w := point d (raw y z)
    w.v=w.x*Residual.H w.a w.b w.n := by
  change d.m*(z.x*Force.valueH y z)/(d.a*d.b)=
    d.m*z.x*(120*(Force.evenHead y z/d.a)*(Force.oddHead y z/d.b)+Force.signal y/(d.a*d.b))
  unfold Force.valueH
  simp only [div_eq_mul_inv,mul_inv]
  ring

#print axioms read_H
#print axioms read_bound
#print axioms read_high
#print axioms lift_high
#print axioms top_product
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! The maximal coefficients of the two triples select the chart, before the two high quotient rows are used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K : Type} [Field K] {A : ValuationSubring K} {a b : K}
    {s : PairScale K} {k : Reserve A.ValueGroup} {w : Point K}

theorem Vanish.orientation {z : Point (ResidueField A)}
    (h : Vanish z a b k) (d : k.d≤k.a*k.b) (e : A.valuation a=k.a)
    (j : A.valuation b=k.b) : Jet.Oriented z := by
  have x := h.even
  have y := h.odd
  have p := h.P
  have q := h.Q
  have l := h.L
  have r := h.Z
  rw [e] at x q r
  rw [j] at y
  rw [e,j] at p l
  rcases k.swap.eq_or_lt with t|t
  · obtain ⟨u,v,o⟩ := k.swapped d t
    right
    refine ⟨p.mpr v,q.mpr o,r.mpr o,?_,?_,mul_zero _⟩
    · by_contra! bad
      exact u.ge.not_gt (x.mp bad)
    exact .inr (.inr (.inr (.inr (.inl (fun h0 => t.ge.not_gt (l.mp h0))))))
  obtain ⟨o,h0⟩ := k.direct t
  left
  refine ⟨l.mpr t,?_,?_,?_⟩
  · by_contra! bad
    exact o.ge.not_gt (y.mp bad)
  · by_contra! bad
    exact k.attained (x.mp ⟨bad.1,bad.2.1,bad.2.2.1⟩) (p.mp bad.2.2.2.2.1)
      (q.mp bad.2.2.2.2.2)
  exact mul_eq_zero.mpr (h0.imp p.mpr q.mpr)

theorem unclip (l : Primary.Low (reduce A (clip w))) : Primary.Low (reduce A w) := by
  intro i hi
  have e := l i hi
  fin_cases i <;> first | exact e | norm_num [Primary.lowOrder] at hi

theorem top_visible (i : Integral A w) (h : w.v=w.x*Residual.H w.a w.b w.n) :
    let z := reduce A w
    z.v=z.x*Residual.H z.a z.b z.n := by
  have t : Integral A (clip w) := ⟨by change A.valuation 0≤1;rw [map_zero];exact zero_le,
    i.it,i.ic,i.iv,by change A.valuation 0≤1;rw [map_zero];exact zero_le,
    i.ia,i.iF,i.iS,i.ib,i.ig,i.ir,i.iN,i.iP,i.iQ,i.iL,i.iZ⟩
  have r := (reads.of_le i.ix).mul (read_H t)
  rw [←h] at r
  exact r.2

#print axioms Vanish.orientation
#print axioms unclip
#print axioms top_visible
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
