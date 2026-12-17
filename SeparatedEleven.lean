module

public import SeparatedInduction
public import AnchorData2
public import AnchorData3
public import AnchorData4
public import AnchorData5
public import AnchorData6
public import AnchorData7
public import AnchorData8
public import AnchorData9
public import AnchorData10
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! IE28 §2: every order 2 through 11 has genuine increasing integer nodes
with all proper nonempty L minors nonzero and only constant positive
nilpotent row scalings. -/

namespace IE28

def certificate2 : QuadrantCertificate 1 :=
  ⟨quotient2,scale2,anchorRows2,anchorResiduals2,checkedData2,quotientData2⟩

def certificate3 : QuadrantCertificate 2 :=
  ⟨quotient3,scale3,anchorRows3,anchorResiduals3,checkedData3,quotientData3⟩

def certificate4 : QuadrantCertificate 3 :=
  ⟨quotient4,scale4,anchorRows4,anchorResiduals4,checkedData4,quotientData4⟩

def certificate5 : QuadrantCertificate 4 :=
  ⟨quotient5,scale5,anchorRows5,anchorResiduals5,checkedData5,quotientData5⟩

def certificate6 : QuadrantCertificate 5 :=
  ⟨quotient6,scale6,anchorRows6,anchorResiduals6,checkedData6,quotientData6⟩

def certificate7 : QuadrantCertificate 6 :=
  ⟨quotient7,scale7,anchorRows7,anchorResiduals7,checkedData7,quotientData7⟩

def certificate8 : QuadrantCertificate 7 :=
  ⟨quotient8,scale8,anchorRows8,anchorResiduals8,checkedData8,quotientData8⟩

def certificate9 : QuadrantCertificate 8 :=
  ⟨quotient9,scale9,anchorRows9,anchorResiduals9,checkedData9,quotientData9⟩

def certificate10 : QuadrantCertificate 9 :=
  ⟨quotient10,scale10,anchorRows10,anchorResiduals10,checkedData10,quotientData10⟩

theorem paper_quadrant_certificate (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 9) :
    Nonempty (QuadrantCertificate n) := by
  interval_cases n
  · exact ⟨certificate2⟩
  · exact ⟨certificate3⟩
  · exact ⟨certificate4⟩
  · exact ⟨certificate5⟩
  · exact ⟨certificate6⟩
  · exact ⟨certificate7⟩
  · exact ⟨certificate8⟩
  · exact ⟨certificate9⟩
  · exact ⟨certificate10⟩

theorem separated_ordinary_to_eleven (k : ℕ) (hk : k ≤ 9) :
    Nonempty (SeparatedOrdinary (k+2)) := by
  induction k with
  | zero => exact separatedBase
  | succ k ih =>
    obtain ⟨C⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨S⟩ := paper_quadrant_certificate (k+1) (by omega) hk
    exact separatedAppend (Nat.succ_pos k) S C

theorem separated_ordinary_eleven : Nonempty (SeparatedOrdinary 11) :=
  separated_ordinary_to_eleven 9 (by decide)

#print axioms IE28.separated_ordinary_eleven

end IE28
