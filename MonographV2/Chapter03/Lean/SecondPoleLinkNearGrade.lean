import SecondPoleLinkNearLimits

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {R : Type} [CommRing R]

def nearZ0 (T V W : R[X]) :=
  4*(V.coeff 3-T.coeff 7)+top30 V W*W.coeff 1+top29 V W*W.coeff 2

def nearZ1 (V W : R[X]) :=
  8*V.coeff 4-2*top30 V W*V.coeff 6

def nearC7 (V W P : R[X]) :=
  -4*(P.coeff 7-P.coeff 11*V.coeff 4)+P.coeff 11*sevenX V W

theorem near_quad (T V W : R[X]) (s r : R) (hr : r^2=0) :
    sevenQuad T V W s r=s^2*nearZ0 T V W+s*r*nearZ1 V W := by
  unfold sevenQuad nearZ0 nearZ1
  rw [hr]
  ring

theorem near_aux_grade (g : Grade R) {T V W P L O : R[X]} {s r : R}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P) (hl : g.Good L)
    (ho : g.Good O) (hs : g.pure 2 s) (hr : g.pure 1 r) :
    g.pure 3 (sevenO V W O) ∧ g.pure 3 (sevenLin T V W P s r) ∧
    g.pure 3 (nearZ0 T V W) ∧ g.pure 0 (nearZ1 V W) ∧
    g.pure 3 (nearC7 V W P) ∧ g.pure 3 (tenCut V W O) ∧
    g.pure 3 (tenCut V W (lowOne T V W P s r)) ∧
    g.pure 3 (tenCut V W (lowTwo T V W P L s r)) ∧
    g.pure 3 (tenCut V W (shiftPair s r*V)) ∧
    g.pure 3 (tenCut V W P) := by
  have num (n : ℕ) : g.pure 0 (n:R) := by
    induction n with
    | zero => rw [Nat.cast_zero];exact g.zero 0
    | succ n ih => rw [Nat.cast_succ];exact g.add ih g.one
  have h2 : g.pure 0 (2:R) := num 2
  have h3 : g.pure 0 (3:R) := num 3
  have h8 : g.pure 0 (8:R) := num 8
  have h30 : g.pure 2 (top30 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 6))) (g.mul h2 (hw 2))
  have h29 : g.pure 1 (top29 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 5))) (g.mul h2 (hw 1))
  have hh (Z : R[X]) (h : g.Good Z) : g.pure 3 (tenCut V W Z) := by
    rw [tenCut,sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.add (g.mul h8 (cut_good g hv h 3))
      (g.neg (g.period (by decide) (g.mul h30 (cut_good g hv h 5)))))
      (g.neg (g.period (by decide) (g.mul h29 (cut_good g hv h 6))))
  obtain ⟨ha,hb,hc⟩ := pair_aux_grade g ht hv hw hp hl hs hr
  obtain ⟨hX,hO,hL,_⟩ := seven_aux_grade g ht hv hw hp hl ho hs hr g.one
  rw [one_mul,one_mul] at hL
  refine ⟨hO,hL,?_,?_,?_,hh _ ho,hh _ ha,hh _ hb,hh _ hc,hh _ hp⟩
  · have h : g.pure 3 (V.coeff 3-T.coeff 7) := by
      rw [sub_eq_add_neg]
      exact g.add (hv 3) (g.neg (g.period (by decide) (ht 7)))
    have h4 : g.pure 0 (4:R) := num 4
    exact g.add (g.add (g.mul h4 h) (g.mul h30 (hw 1))) (g.mul h29 (hw 2))
  · rw [nearZ1,sub_eq_add_neg]
    exact g.add (g.period (by decide) (g.mul h8 (hv 4)))
      (g.neg (g.period (by decide) (g.mul (g.mul h2 h30) (hv 6))))
  have h4 : g.pure 0 (4:R) := num 4
  have hj : g.pure 3 (P.coeff 7-P.coeff 11*V.coeff 4) := by
    rw [sub_eq_add_neg]
    exact g.add (g.period (by decide) (hp 7))
      (g.neg (g.period (by decide) (g.mul (hp 11) (hv 4))))
  exact g.add (g.mul (g.neg h4) hj) (g.period (by decide) (g.mul (hp 11) hX))

#print axioms nearZ0
#print axioms nearZ1
#print axioms nearC7
#print axioms near_quad
#print axioms near_aux_grade
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
