import FirstPoleWideRowUpper
import FirstPoleWideSupport
import FirstPoleWideBasis

/-! Cross products cancel the common quotient variable. The resulting minors control the three entries even at a pole of the multiplier. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable {α β : K} {R : ℕ → CubicRow K}
variable (h : Window A ω T V W L P O t c s r z) (m : 1<A.valuation (z^2*c))
variable (b : Linked A α β (view A ω V) (view A ω W) (view A ω L) (view A ω P) R)

include h m

theorem Window.equal_minor {a d : K} (i j : ℕ) (hi : low i) (hj : low j)
    (ha : A.valuation a≤1) (hd : A.valuation d≤1)
    (e : a*minorF ω L P j=d*minorF ω L P i)
    (ta : A.valuation (z^2*c*z*(a-readP ω V P i))<1)
    (td : A.valuation (z^2*c*z*(d-readP ω V P j))<1) :
    red A a*direction (view A ω V) (view A ω W) j=
      red A d*direction (view A ω V) (view A ω W) i := by
  obtain ⟨_,hu,r⟩ := h.three_inputs m.le i hi
  obtain ⟨_,hv,s⟩ := h.three_inputs m.le j hj
  exact rule_minor (reads.of_le ha) (reads.of_le hd) (h.read_direction i hi)
    (h.read_direction j hj) hu hv h.tiny ta td e r s

variable (side : ∀ i, low i → (R i).z=minorF ω L P i)
variable (near : ∀ i, low i → A.valuation (z^2*c*z*((R i).q-readP ω V P i))<1)
include b side

theorem Window.at_infinity (ta : 1<A.valuation α) (small : A.valuation (z^2*c*z)<1) :
    let v := view A ω V
    let w := view A ω W
    firstK v w*(v 3-2*w 2*w 1)=thirdCubic v w*firstK v w := by
  intro v w
  have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ta).ne'
  have q : A.valuation α⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ta
  have eq (i : ℕ) (hi : low i) : (R i).reverse.equation α⁻¹ 0 (β/α^3) := by
    have t := (b.law i hi).flip n
    rwa [zero_div] at t
  let X i := (R i).reverse.run α⁻¹
  have bd (i : ℕ) (hi : low i) : A.valuation (X i)≤1 :=
    (b.good i hi).reverse.bound q.le
  have sm (i : ℕ) (hi : low i) : A.valuation (z^2*c*z*(X i-readP ω V P i))<1 :=
    coefficient_suppressed (A.valuation.map_sub_le (bd i hi) (h.read_entry i).1) small
  have e : X 6*minorF ω L P 3=X 3*minorF ω L P 6 := by
    rw [←side 3 (by decide),←side 6 (by decide)]
    exact input_minor (eq 6 (by decide)) (eq 3 (by decide))
  have row := h.equal_minor m 6 3 (by decide) (by decide) (bd 6 (by decide)) (bd 3 (by decide))
    e (sm 6 (by decide)) (sm 3 (by decide))
  have x : red A (X 6)=firstK v w :=
    ((b.good 6 (by decide)).reverse.limit q).trans b.e6
  have y : red A (X 3)=thirdCubic v w :=
    ((b.good 3 (by decide)).reverse.limit q).trans b.e3
  rw [x,y] at row
  exact row

include near
theorem Window.at_finite (ta : A.valuation α≤1) (small : A.valuation (z^2*c*z*α)<1)
    (i j : ℕ) (hi : low i) (hj : low j) :
    red A ((R i).run α)*direction (view A ω V) (view A ω W) j=
      red A ((R j).run α)*direction (view A ω V) (view A ω W) i := by
  have e : (R i).run α*minorF ω L P j=(R j).run α*minorF ω L P i := by
    rw [←side j hj,←side i hi]
    exact input_minor (b.law i hi) (b.law j hj)
  exact h.equal_minor m i j hi hj ((b.good i hi).bound ta) ((b.good j hj).bound ta)
    e (perturbation (b.good i hi) ta small (near i hi))
    (perturbation (b.good j hj) ta small (near j hj))

theorem Window.at_zero (ta : A.valuation α<1) (small : A.valuation (z^2*c*z*α)<1)
    (i j : ℕ) (hi : low i) (hj : low j) :
    entry (view A ω V) (view A ω P) i*direction (view A ω V) (view A ω W) j=
      entry (view A ω V) (view A ω P) j*direction (view A ω V) (view A ω W) i := by
  have e := h.at_finite m b side near ta.le small i j hi hj
  rwa [(b.good i hi).limit ta,(b.good j hj).limit ta,b.center i hi,b.center j hj] at e

#print axioms Window.equal_minor
#print axioms Window.at_infinity
#print axioms Window.at_zero
end

section

variable {A : ValuationSubring K} {α β : K} {v w l p : ℕ → ResidueField A}
variable {R : ℕ → CubicRow K}

theorem aligned (nz : firstK v w≠0 ∨ directionL v w≠0 ∨ directionH v w≠0)
    (m : ∀ i j, low i → low j →
      entry v p i*direction v w j=entry v p j*direction v w i) :
    ∃ d : ResidueField A, entry v p 6=d*firstK v w ∧ entry v p 5=d*directionL v w ∧
      entry v p 3=d*(v 3-2*w 2*w 1) := by
  have n : firstK v w≠0 ∨ directionL v w≠0 ∨ v 3-2*w 2*w 1≠0 := by
    by_contra! e
    obtain ⟨a,b,c⟩ := e
    have h : directionH v w=0 := by
      unfold firstK at a
      unfold directionL at b
      unfold directionH
      linear_combination c-w 1*a-w 2*b
    exact nz.elim (fun u => u a) (fun u => u.elim (fun z => z b) (fun z => z h))
  exact minor_linearity n
    (m 6 5 (by decide) (by decide)) (m 6 3 (by decide) (by decide))
    (m 5 3 (by decide) (by decide))

theorem reverse_impossible [CharZero (ResidueField A)]
    (k : firstK v w≠0) (b : directionL v w≠0) (h : directionH v w=0)
    (e : firstK v w*(v 3-2*w 2*w 1)=thirdCubic v w*firstK v w) : False := by
  rw [mul_comm (thirdCubic v w)] at e
  have q := mul_left_cancel₀ k e
  apply (mul_ne_zero (mul_ne_zero (show (2:ResidueField A)≠0 from two_ne_zero) k) b)
  unfold firstK directionL
  unfold directionH at h
  unfold thirdCubic at q
  linear_combination 2*h-q

theorem Linked.run_read (h : Linked A α β v w l p R)
    (ta : A.valuation α≤1) (i : ℕ) (hi : low i) :
    red A ((R i).run α) = entry v p i+
      red A α*(red A (R i).m+red A α*(red A (R i).n+red A α*red A (R i).e)) := by
  have b := h.good i hi
  have a := reads.of_le ta
  have q := (reads.of_le b.q).add (a.mul ((reads.of_le b.m).add
    (a.mul ((reads.of_le b.n).add (a.mul (reads.of_le b.e))))))
  rw [←h.center i hi]
  exact q.2

#print axioms aligned
#print axioms reverse_impossible
#print axioms Linked.run_read
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable {α β : K} {R : ℕ → CubicRow K}
variable (h : Window A ω T V W L P O t c s r z) (m : 1<A.valuation (z^2*c))
variable (b : Linked A α β (view A ω V) (view A ω W) (view A ω L) (view A ω P) R)
variable (side : ∀ i, low i → (R i).z=minorF ω L P i)
variable (near : ∀ i, low i → A.valuation (z^2*c*z*((R i).q-readP ω V P i))<1)

include h m b side near

theorem Window.align (ta : A.valuation α<1) (small : A.valuation (z^2*c*z*α)<1)
    (nz : firstK (view A ω V) (view A ω W)≠0 ∨ directionL (view A ω V) (view A ω W)≠0 ∨
      directionH (view A ω V) (view A ω W)≠0) :
    let v := view A ω V
    let w := view A ω W
    let p := view A ω P
    ∃ d : ResidueField A, entry v p 6=d*firstK v w ∧ entry v p 5=d*directionL v w ∧
      entry v p 3=d*(v 3-2*w 2*w 1) :=
  aligned nz (h.at_zero m b side near ta small)

variable [CharZero (ResidueField A)]

theorem Window.unit_multiplier (ta : A.valuation α≤1) (small : A.valuation (z^2*c*z)<1)
    (k : firstK (view A ω V) (view A ω W)≠0)
    (d : directionH (view A ω V) (view A ω W)=0)
    (aux : ∀ D : IntermediateField ℚ (ResidueField A),
      BasisEntries (view A ω V) (view A ω W) (view A ω L) (view A ω P) D →
      view A ω V 3∈D → ∀ i, low i →
        red A (R i).m∈D ∧ red A (R i).n∈D ∧ red A (R i).e∈D) :
    two_extra (view A ω V) (view A ω W) (view A ω L) (view A ω P) := by
  let v := view A ω V
  let w := view A ω W
  let a := red A ((R 6).run α)/firstK v w
  have y := (h.pole_vanish m).1
  apply y.projection d (red A α) a
  intro D f v3 qa ba i hi
  obtain ⟨e1,e2,e3⟩ := aux D f v3 i hi
  obtain ⟨two,u,l⟩ := f.factors
  have g : direction v w i∈D := by
    rcases hi with rfl|rfl|rfl
    · exact u
    · exact l
    exact D.sub_mem v3 (D.mul_mem (D.mul_mem two f.w2) f.w1)
  have p := h.at_finite m b side near ta (coefficient_suppressed ta small) i 6 hi (by decide)
  change red A ((R i).run α)*firstK v w=red A ((R 6).run α)*direction v w i at p
  have tt : red A ((R i).run α)=a*direction v w i := by
    unfold a
    rw [div_mul_eq_mul_div,←p,mul_div_cancel_right₀ _ k]
  have u0 : red A ((R i).run α)∈D := tt.symm ▸ D.mul_mem ba g
  rw [b.run_read ta i hi] at u0
  have j := D.mul_mem qa (D.add_mem e1 (D.mul_mem qa (D.add_mem e2 (D.mul_mem qa e3))))
  have e := D.sub_mem u0 j
  rwa [add_sub_cancel_right] at e

#print axioms Window.align
#print axioms Window.unit_multiplier
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
