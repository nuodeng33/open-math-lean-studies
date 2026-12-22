module

public import StructureCompetition.PencilSelection.RatioExtension

/-!
# Arithmetic graphs for the two mixed residues

PAIR-OBSTRUCTION.md §5. The residue recursion is certified in
the same rational calculus as the trial response. Its fixed
denominators are independent of the two recovered parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure OddRule (x : TrialSpace) (g : TrialSpace → OddRows) : Prop where
  h2 : TrialScalar x (fun y => (g y).x2)
  h3 : TrialScalar x (fun y => (g y).x3)
  h4 : TrialScalar x (fun y => (g y).x4)
  h5 : TrialScalar x (fun y => (g y).x5)
  h6 : TrialScalar x (fun y => (g y).x6)
  h7 : TrialScalar x (fun y => (g y).x7)
  h9 : TrialScalar x (fun y => (g y).x9)

variable {x : TrialSpace} {g : TrialSpace → OddRows} {p : TrialSpace → ℝ[X]}
  {a b : TrialSpace → ℝ}

theorem TrialRows.read (h : TrialRows x p) : OddRule x (fun y => readOdd (p y)) :=
  ⟨h 18,h 17,h 16,h 15,h 14,h 13,h 11⟩

theorem OddRule.divide (h : OddRule x g) (ha : TrialScalar x a) (hb : TrialScalar x b) :
    OddRule x (fun y => (g y).divide (a y) (b y)) := by
  have h2 := h.h2.sub ha
  have h3 := h.h3.sub hb
  have h4 := h.h4.sub (ha.mul h2)
  have h5 := (h.h5.sub (ha.mul h3)).sub (hb.mul h2)
  have h6 := (h.h6.sub (ha.mul h4)).sub (hb.mul h3)
  have h7 := (h.h7.sub (ha.mul h5)).sub (hb.mul h4)
  exact ⟨h2,h3,h4,h5,h6,h7,(h.h9.sub (ha.mul h7)).sub (hb.mul h6)⟩

theorem OddRule.residue (h : OddRule x g) (ha : TrialScalar x a) (hb : TrialScalar x b) :
    TrialScalar x (fun y => (g y).residue) ∧
    TrialScalar x (fun y => (g y).slope (a y) (b y)) := by
  have ht := TrialScalar.const (x := x) 2
  have h2 := h.h2.div_const 2
  have h3 := h.h3.div_const 2
  have h4 := (h.h4.sub (h2.pow 2)).div_const 2
  have h5 := (h.h5.sub ((ht.mul h2).mul h3)).div_const 2
  have h6 := ((h.h6.sub (h3.pow 2)).sub ((ht.mul h2).mul h4)).div_const 2
  have h7 := ((h.h7.sub ((ht.mul h2).mul h5)).sub ((ht.mul h3).mul h4)).div_const 2
  have h9 := ht.mul (((h2.mul h7).add (h3.mul h6)).add (h4.mul h5))
  have slope := ((h5.sub (ha.mul h3)).sub (hb.mul h2)).add ((ht.mul ha).mul hb)
  exact ⟨(h.h9.sub h9).div_const 2,slope.neg.div_const 2⟩

def trialDet (y : TrialSpace) : ℝ :=
  let f := trialFirst (upper y)
  let g := trialSecond (upper y) (lower y)
  let r := trialRatio y
  let a := alphaQ r
  let b := betaQ r
  let w := (readOdd g).divide a b
  pairedMinor r (g.coeff 18-f.coeff 22/2) (g.coeff 17-f.coeff 21/2)
    w.residue (w.slope a b)

theorem GuardedTrial.det (h : GuardedTrial x) : TrialScalar x trialDet := by
  have hp := h.2.1.first_rule
  have hq := h.2.1.second_rule
  have r := h.2.1.ratio_rule
  obtain ⟨hα,hβ⟩ := h.parameters
  obtain ⟨hk,hm⟩ := (hq.read.divide hα hβ).residue hα hβ
  have hu := (((hq 18).sub ((hp 22).div_const 2)).sub (r 2)).sub hα
  have hv := (((hq 17).sub ((hp 21).div_const 2)).sub (r 3)).sub hβ
  have hx := ((r 10).add (hα.mul (r 8))).add (hβ.mul (r 7))
  have hy := ((r 11).add (hα.mul (r 9))).add (hβ.mul (r 8))
  exact ((((r 6).mul hv).mul hk).sub (((r 7).mul hu).mul hk)).add
    (hm.mul ((hu.mul hy).sub (hv.mul hx)))

end
end StructureCompetition.PencilSelection
