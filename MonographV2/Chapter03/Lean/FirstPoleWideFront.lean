import FirstPoleWideFrame
import FirstPoleWideCounts
import FirstPoleWideSlots

/-! Read the three projected columns, the corrected third coefficient and the seventh quotient slot at the first odd scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

abbrev low (i : ℕ) : Prop := i=6 ∨ i=5 ∨ i=3

def direction {E : Type} [Field E] (v w : ℕ → E) (i : ℕ) :=
  if i=6 then firstK v w else if i=5 then directionL v w else v 3-2*w 2*w 1

def shiftD (ω : K) (V W : K[X]) (i : ℕ) := (-cut V i (W*W))/ω^(i%2)
def minorF (ω : K) (L P : K[X]) (i : ℕ) :=
  (L.coeff i-(if i=3 then P.coeff 11 else 0))/ω^(i%2)
def readP (ω : K) (V P : K[X]) (i : ℕ) := cut V i P/ω^(i%2)

variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.read_entry (i : ℕ) :
    reads A (readP ω V P i) (entry (view A ω V) (view A ω P) i) := by
  have a := reads.at_grade h.ne h.good.p i
  have b := reads.at_grade h.ne h.good.v0 i
  have c := reads.even (i:=8) h.good.p (by decide)
  rw [readP,cut,sub_div,mul_div_assoc]
  exact a.sub (c.mul b)

theorem Window.read_minor (p : view A ω P 11=0) (i : ℕ) :
    reads A (minorF ω L P i) (view A ω L i) := by
  unfold minorF
  by_cases a : i=3
  · subst i
    rw [ite_eq_left rfl,show (3:ℕ)%2=1 by decide,pow_one,sub_div]
    have m := (reads.odd (i:=3) h.ne h.good.l (by decide)).sub
      (reads.odd (i:=11) h.ne h.good.p (by decide))
    rw [p,sub_zero] at m
    exact m
  rw [ite_eq_right a,sub_zero]
  exact reads.at_grade h.ne h.good.l i

theorem Window.read_direction (i : ℕ) (hi : low i) :
    reads A (shiftD ω V W i) (direction (view A ω V) (view A ω W) i) := by
  obtain ⟨a,b,c,_⟩ := slope_slots h.oct h.quart
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  unfold shiftD direction
  rcases hi with rfl|rfl|rfl
  · rw [a,neg_sub,show (6:ℕ)%2=0 by decide,pow_zero,div_one,ite_eq_left rfl]
    exact (reads.even (i:=6) h.good.v0 (by decide)).sub k.twice
  · rw [b,neg_sub,show (5:ℕ)%2=1 by decide,pow_one,sub_div,mul_div_assoc,
      ite_eq_right (by decide),ite_eq_left rfl]
    exact (reads.odd (i:=5) h.ne h.good.v0 (by decide)).sub l.twice
  rw [c,neg_sub,show (3:ℕ)%2=1 by decide,pow_one,sub_div,mul_div_assoc,
    ite_eq_right (by decide),ite_eq_right (by decide)]
  exact (reads.odd (i:=3) h.ne h.good.v0 (by decide)).sub (k.twice.mul l)

#print axioms Window.read_entry
#print axioms Window.read_minor
#print axioms Window.read_direction
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}


def adjustedN (V P : K[X]) := V.coeff 4*P.coeff 11-P.coeff 7
def adjustedJ (W L : K[X]) := L.coeff 3-W.coeff 2*L.coeff 5-W.coeff 1*L.coeff 6
def adjustedH (V W : K[X]) :=
  V.coeff 3-V.coeff 6*W.coeff 1-V.coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.n_read : reads A (adjustedN V P/ω) (directionN (view A ω V) (view A ω P)) := by
  rw [adjustedN,sub_div,mul_div_assoc]
  exact ((reads.even (i:=4) h.good.v0 (by decide)).mul
    (reads.odd (i:=11) h.ne h.good.p (by decide))).sub (reads.odd (i:=7) h.ne h.good.p (by decide))

theorem Window.j_read :
    reads A (adjustedJ W L/ω) (directionJ (view A ω W) (view A ω L)) := by
  have f := reads.even (i:=6) h.good.l (by decide)
  have g := reads.odd (i:=5) h.ne h.good.l (by decide)
  have j := reads.odd (i:=3) h.ne h.good.l (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  unfold adjustedJ
  rw [sub_div,sub_div,mul_div_assoc (W.coeff 2),
    show W.coeff 1*L.coeff 6/ω=W.coeff 1/ω*L.coeff 6 by ring]
  exact (j.sub (k.mul g)).sub (l.mul f)

theorem Window.h_read :
    reads A (adjustedH V W/ω) (directionH (view A ω V) (view A ω W)) := by
  have f := reads.even (i:=6) h.good.v0 (by decide)
  have g := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have j := reads.odd (i:=3) h.ne h.good.v0 (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  have m := ((j.sub (f.mul l)).sub (g.mul k)).add (k.twice.mul l)
  unfold adjustedH directionH
  convert m using 1
  ring

#print axioms Window.n_read
#print axioms Window.j_read
#print axioms Window.h_read
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
