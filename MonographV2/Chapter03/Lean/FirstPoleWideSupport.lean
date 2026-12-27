import FirstPoleTransform
import FirstPoleWideFrame
import FirstPoleWideLogic

/-! Relate the cubic quotient to the two residue slopes. Eliminating its multiplier by a minor works even at a pole. The independent label combination then rules out a unit constant ratio at the target scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4050000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

variable {A : ValuationSubring K} {α β : K}

def thirdCubic {E : Type} [Field E] (v w : ℕ → E) :=
  2*(v 5-w 1)*(v 6-w 2)-v 3

structure Linked (A : ValuationSubring K) (α β : K)
    (v w l p : ℕ → ResidueField A) (R : ℕ → CubicRow K) : Prop where
  good : ∀ i, i=6 ∨ i=5 ∨ i=3 → (R i).Integral A
  law : ∀ i, i=6 ∨ i=5 ∨ i=3 → (R i).equation α 0 β
  center : ∀ i, i=6 ∨ i=5 ∨ i=3 → red A (R i).q=entry v p i
  side : ∀ i, i=6 ∨ i=5 ∨ i=3 → red A (R i).z=l i
  e6 : red A (R 6).e=firstK v w
  e5 : red A (R 5).e=directionL v w
  e3 : red A (R 3).e=thirdCubic v w

variable {v w l p : ℕ → ResidueField A} {R : ℕ → CubicRow K}
variable (h : Linked A α β v w l p R)
include h

theorem Linked.normal (ha : A.valuation α<1)
    (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    reads A (β*(R i).z) (-entry v p i) := by
  have e := h.law i hi
  rw [CubicRow.equation,zero_mul,add_eq_zero_iff_eq_neg] at e
  have g := h.good i hi
  have f : reads A ((R i).run α) (entry v p i) :=
    ⟨g.bound ha.le,(g.limit ha).trans (h.center i hi)⟩
  rw [show β*(R i).z= -((R i).run α) by rw [e,neg_neg]]
  have m := (show reads A 0 0 from ⟨(map_zero _).le.trans zero_le,red_zero _⟩).sub f
  simpa only [zero_sub] using m

theorem Linked.bounded (ha : A.valuation α<1) (hf : l 6≠0) :
    A.valuation β≤1 := by
  have g := h.good 6 (by decide)
  have unit := val_unit (show reads A (R 6).z (l 6) from ⟨g.z,h.side 6 (by decide)⟩) hf
  have r := (h.normal ha 6 (by decide)).1
  rwa [map_mul,unit,mul_one] at r

theorem Linked.back (ha : A.valuation α<1) (hb : A.valuation β≤1)
    (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    entry v p i+red A β*l i=0 := by
  have e := (h.normal ha i hi).2
  rw [red_mul hb (h.good i hi).z,h.side i hi] at e
  rw [e,add_neg_cancel]

theorem Linked.pole (ha : 1<A.valuation α) :
    l 6*(2*firstK v w*directionL v w-directionH v w)=firstK v w*directionJ w l := by
  have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ha).ne'
  have i : A.valuation α⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  have raw (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
      (R j).reverse.run α⁻¹ + β/α^3*(R j).z=0 := by
    have a := (h.law j hj).flip n
    rw [CubicRow.equation,zero_div,zero_mul] at a
    exact a
  have minor (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
      l 6*red A (R j).e=firstK v w*l j := by
    have x : (R 6).z*(R j).reverse.run α⁻¹=(R 6).reverse.run α⁻¹*(R j).z := by
      linear_combination (R 6).z*raw j hj-(R j).z*raw 6 (by decide)
    have a := h.good 6 (by decide)
    have b := h.good j hj
    have e := congrArg (red A) x
    rw [red_mul a.z (b.reverse.bound i.le),red_mul (a.reverse.bound i.le) b.z,
      b.reverse.limit i,a.reverse.limit i,h.side 6 (by decide),h.side j hj] at e
    change l 6*red A (R j).e=red A (R 6).e*l j at e
    rwa [h.e6] at e
  have r := minor 3 (by decide)
  have g := minor 5 (by decide)
  rw [h.e3] at r
  rw [h.e5] at g
  have e : 2*firstK v w*directionL v w-directionH v w=
      thirdCubic v w-w 2*directionL v w-w 1*firstK v w := by
    unfold firstK directionL directionH thirdCubic
    ring
  rw [e]
  unfold directionJ
  linear_combination r-w 2*g

#print axioms Linked.normal
#print axioms Linked.back
#print axioms Linked.pole
end

section

variable {A : ValuationSubring K} {α β H J : K}
variable {v w l p : ℕ → ResidueField A} {R : ℕ → CubicRow K}

structure Pivot (A : ValuationSubring K) (α β H J : K)
    (v w l p : ℕ → ResidueField A) (R : ℕ → CubicRow K) : Prop where
  link : Linked A α β v w l p R
  hread : reads A H (directionH v w)
  jread : reads A J (directionJ w l)
  psmall : A.valuation (α*H)<1
  nread : reads A (α*J) (directionN v p)
  pzero : p 11=0

variable (h : Pivot A α β H J v w l p R)
include h

theorem Pivot.tiny (hn : directionH v w≠0) : A.valuation α<1 := by
  have t := h.psmall
  rwa [map_mul,val_unit h.hread hn,mul_one] at t

theorem Pivot.second (hn : directionN v p=0) : p 7=0 := by
  rwa [directionN,h.pzero,mul_zero,zero_sub,neg_eq_zero] at hn

theorem Pivot.affine {q : ResidueField A} (q0 : q≠0) (two : (2:ResidueField A)≠0)
    (e : directionH v w=2*q*directionJ w l) (b : A.valuation α≤1) : directionN v p=0 := by
  have z := equal_read_zero ((reads.of_le b).mul h.hread) h.psmall
  have n := h.nread.2.symm.trans ((reads.of_le b).mul h.jread).2
  rw [n]
  apply (mul_eq_zero.mp (show 2*q*(red A α*directionJ w l)=0 by
    rw [e] at z
    linear_combination z)).resolve_left (mul_ne_zero two q0)

variable [CharZero (ResidueField A)]

theorem Pivot.angle {q : ResidueField A} (qn : q≠0)
    (f : firstK v w=2*q*l 6) (g : directionL v w=2*q*l 5)
    (j : directionH v w=2*q*directionJ w l)
    (s : firstK v w*l 5+directionL v w*l 6-directionJ w l+q*directionN v p=0) :
    directionN v p=0 ∧ directionH v w=2*firstK v w*directionL v w := by
  refine unit_angle qn f g j s ?_
  rcases le_or_gt (A.valuation α) 1 with t|t
  · exact Or.inl (h.affine qn two_ne_zero j t)
  have z := tiny_factor zero_lt_one t h.psmall.le
  exact Or.inr ⟨equal_read_zero h.hread z,h.link.pole t⟩

theorem Pivot.realized {q : ResidueField A} (qn : q≠0)
    (f : firstK v w=2*q*l 6) (g : directionL v w=2*q*l 5)
    (j : directionH v w=2*q*directionJ w l)
    (s : firstK v w*l 5+directionL v w*l 6-directionJ w l+q*directionN v p=0)
    (label : 24*directionH v w-15*firstK v w*directionL v w≠0) :
    two_extra v w l p := by
  obtain ⟨n,y⟩ := h.angle qn f g j s
  obtain ⟨z,t,_⟩ := (residual_labels_split y).2 label
  have a := h.tiny z
  have fn : l 6≠0 := fun e => t (f.trans (by rw [e,mul_zero]))
  have b := h.link.bounded a fn
  exact unit_count qn h.pzero (h.second n) f g y j
    (h.link.back a b 6 (by decide)) (h.link.back a b 5 (by decide))
    (h.link.back a b 3 (by decide))

#print axioms Pivot.angle
#print axioms Pivot.realized
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
