module

public import StructureCompetition.SignedGluing.Unsigned

/-!
# Rational recovery of normalized leading rows

SIGNED-GLUING.md §2. Work on the full Euclidean product, including
points outside the polynomial incidence. All guards are tested before
the inverse of the reduced prefix is taken.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def trialTop (x : TrialSpace) := trialFirst (upper x)
def trialLow (x : TrialSpace) := trialOctic (upper x) (lower x)
def trialTable (x : TrialSpace) := solveTable (trialTop x) (trialLow x)
def base (x : TrialSpace) := trialPrefix (upper x) (lower x)
def window (x : TrialSpace) := Regular (upper x) (lower x)

variable {P : Prefix} {f g : ℝ[X]} {x : TrialSpace}

theorem WeakPoint.unpack (h : WeakPoint P f g) :
    upper (packed f g) = f ∧ lower (packed f g) = g :=
  ⟨upper_packed (h.degree.trans_le (by decide)) _,lower_packed (h.oct.degree.trans_le (by decide)) _⟩

theorem WeakPoint.in_window (h : WeakPoint P f g) (hh : P.h ≠ 0) : window (packed f g) := by
  rw [window,h.unpack.1,h.unpack.2]
  exact h.regular hh

theorem WeakPoint.base_eq (h : WeakPoint P f g) (hh : P.h ≠ 0) : base (packed f g) = P := by
  rw [base,h.unpack.1,h.unpack.2]
  exact h.trial hh

theorem WeakPoint.trial_top (h : WeakPoint P f g) : trialTop (packed f g) = f := by
  rw [trialTop,h.unpack.1,h.normal.1]

theorem window.top_rule (h : window x) : TrialRows x trialTop := by
  have ht := (trial_upper x).monic h.1
  have hs := ((ht 23).neg).div_const 24
  exact ht.taylor (d:=64) (fun y => (natDegree_C_mul_le ..).trans (unpack_cap y.1)) hs

theorem window.low_rule (h : window x) : TrialRows x trialLow := by
  have hs := (((trial_upper x).monic h.1 23).neg).div_const 24
  exact ((trial_lower x).monic h.2.1).taylor (d:=64)
    (fun y => (natDegree_C_mul_le ..).trans (unpack_cap y.2)) hs

theorem window.base_h (h : window x) : (base x).h ≠ 0 := by
  have he : (base x).h = (trialTable x).res := by
    change (trialTable x).representative.h = _
    simp only [BasisData.representative,Prefix.h,Prefix.u,Prefix.v,BasisData.res]
    ring
  rw [he]
  exact h.2.2.2

end
end StructureCompetition.SignedGluing
