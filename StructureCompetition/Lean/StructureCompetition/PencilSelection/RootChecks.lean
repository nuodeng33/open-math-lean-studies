module

public import StructureCompetition.PencilSelection.RootWindows

/-!
# The nonzero entries and the two signs on each end

PENCIL-SELECTION.md §1. The checks take the product of the full
parameter box and both root windows. Interval signs include the
nonzero mass, both scales and the final affine intercept.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def CheckedChart.rho (D : CheckedChart) (P : CheckedPrefix) (x : CheckedScalar) :=
  D.r-D.last P x/(P.h*D.alpha P x)

def endTests (D : CheckedChart) (P : CheckedPrefix) (x : CheckedScalar) : Bool :=
  (2*x+D.linear.p).nonzero && (D.det x).nonzero && (D.mass x).nonzero &&
    (D.alpha P x).nonzero && (D.nu P x).nonzero && (D.last P x).nonzero

def positionTests (z : InBox) (a : rootWindow lowerProposal) (b : rootWindow upperProposal) :=
  let D := checkedChart z
  let P := checkedPrefix z
  let x := rootScalar a
  let y := rootScalar b
  endTests D P x && endTests D P y &&
    (x*100-23).positive && (25-x*100).positive &&
    (y*100-36).positive && (38-y*100).positive &&
    (D.alpha P x).negative && (D.alpha P y).positive &&
    (D.last P x).positive && (D.last P y).negative &&
    ((D.rho P x-D.rho P y)*1000-13).positive

theorem position_checked (z : InBox) (a : rootWindow lowerProposal)
    (b : rootWindow upperProposal) : positionTests z a b = true := by
  change positionTests midSeed (rootMid lowerProposal) (rootMid upperProposal) = true
  decide +kernel

def RegularEnd (D : Chart) (P : Prefix) (x : ℝ) :=
  GoodRoot D P x ∧ D.mass P x ≠ 0 ∧ D.nu P x ≠ 0

def separatedRatio (D : Chart) (P : Prefix) (x y : ℝ) :=
  13/1000 < (D.r-D.j P x/(P.h*D.alpha P x))-(D.r-D.j P y/(P.h*D.alpha P y))

structure RootPair (D : Chart) (P : Prefix) (x y : ℝ) : Prop where
  first : RegularEnd D P x
  second : RegularEnd D P y
  lower : 23/100 < x ∧ x < 25/100
  upper : 36/100 < y ∧ y < 38/100
  signs : D.alpha P x < 0 ∧ 0 < D.alpha P y ∧ 0 < D.j P x ∧ D.j P y < 0
  ratio : separatedRatio D P x y

theorem regularEnd_of_tests {D : CheckedChart} {P : CheckedPrefix} {x : CheckedScalar}
    (h : endTests D P x = true) (he : (D.val.fiber P.val x.val).p = 0) :
    RegularEnd D.val P.val x.val := by
  simp only [endTests,Bool.and_eq_true] at h
  exact ⟨⟨he,CheckedScalar.ne h.1.1.1.1.1,CheckedScalar.ne h.1.1.1.1.2,
    CheckedScalar.ne h.1.1.2,CheckedScalar.ne h.2⟩,CheckedScalar.ne h.1.1.1.2,
    CheckedScalar.ne h.1.2⟩

theorem seed_root_pair (z : InBox) :
    ∃ x y, RootPair (seedChart z.val) (seedPrefix z.val) x y := by
  obtain ⟨a,b,ha,hb⟩ := seed_brackets z
  have h := position_checked z a b
  simp only [positionTests,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,hl⟩,hu⟩,hl'⟩,hu'⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  have he : 0 < a.val*100-23 := CheckedScalar.pos hl
  have hf : 0 < 25-a.val*100 := CheckedScalar.pos hu
  have hg : 0 < b.val*100-36 := CheckedScalar.pos hl'
  have hh : 0 < 38-b.val*100 := CheckedScalar.pos hu'
  refine ⟨a.val,b.val,regularEnd_of_tests h₁ ha,regularEnd_of_tests h₂ hb,
    ⟨by linarith only [he],by linarith only [hf]⟩,
    ⟨by linarith only [hg],by linarith only [hh]⟩,
    ⟨CheckedScalar.neg h₃,CheckedScalar.pos h₄,CheckedScalar.pos h₅,CheckedScalar.neg h₆⟩,?_⟩
  let D := checkedChart z
  let P := checkedPrefix z
  let q := (D.rho P (rootScalar a)).val-(D.rho P (rootScalar b)).val
  have hk : 0 < q*1000-13 := CheckedScalar.pos h₇
  change 13/1000 < q
  linarith only [hk]

end
end StructureCompetition.PencilSelection
