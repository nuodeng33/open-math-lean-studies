module

public import StructureCompetition.SevenMarks.SumLayers

/-!
# The real projective count with multiplicities

SEVEN-MARK-BOUND-CHECK.md §1. Any single nonzero test suffices.
The two degree-eight tests give seven and the degree-six test gives
five, after the automatic root at infinity is removed.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {S : Finset Marking} {y : Curve} {t : ℝ} {p : ℝ[X]} {n : ℕ}

theorem Curve.listed.weight (h : y.valid) (hs : y.listed S)
    (hp : p ≠ 0) (h₁ : ∀ t, y.marked t → p.IsRoot t)
    (h₂ : ∀ t, fourZero y.axes (y.atRow t) → (X-C t)^2 ∣ p)
    (hd : p.natDegree ≤ n+1) (he : y.infinite → p.natDegree ≤ n) :
    S.card ≤ n+1 := by
  have hu (t : ℝ) : (layer S (some t)).card ≤ rootMultiplicity t p := by
    rcases (layer S (some t)).eq_empty_or_nonempty with ht|ht
    · simp [ht]
    rcases le_or_gt (layer S (some t)).card 1 with i|i
    · exact i.trans ((rootMultiplicity_pos hp).mpr (h₁ t (hs.present ht)))
    exact (hs.bound h t).trans ((le_rootMultiplicity_iff hp).mpr (h₂ t (hs.double h i)))
  have hf := hs.infinity
  apply (weighted_layers p hu).trans
  split at hf
  · next hi => have := he hi;omega
  omega

theorem Curve.listed.five (h : y.valid) (hs : y.listed S)
    (hc : y.c₆ ≠ 0) : S.card ≤ 5 :=
  hs.weight (n:=4) h hc (fun _ ht => (Curve.test_roots h ht).2.2)
    (fun _ ht => (Curve.double_root ht).2.2)
    (Curve.degrees h).2.2 (fun he => (Curve.smaller h he).2.2)

theorem Curve.listed.seven (h : y.valid) (hs : y.listed S)
    (hi : ¬ y.identical) : S.card ≤ 7 := by
  by_cases ha : y.rA = 0
  · by_cases hb : y.rB = 0
    · exact (hs.five h (fun hc => hi ⟨ha,hb,hc⟩)).trans (by decide)
    exact hs.weight (n:=6) h hb (fun _ ht => (Curve.test_roots h ht).2.1)
      (fun _ ht => (Curve.double_root ht).2.1)
      (Curve.degrees h).2.1 (fun he => (Curve.smaller h he).2.1)
  exact hs.weight (n:=6) h ha (fun _ ht => (Curve.test_roots h ht).1)
    (fun _ ht => (Curve.double_root ht).1)
    (Curve.degrees h).1 (fun he => (Curve.smaller h he).1)

end
end StructureCompetition.SevenMarks
