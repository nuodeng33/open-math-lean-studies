import KSFinalUsBands

namespace KSFinal
namespace UniversalSource

open HodgeWidth

abbrev Demand (ι : Type*) := ℕ × Vec ι
abbrev Slack (ι : Type*) := ℕ × (ι → ℕ) × (ι → ℕ)

variable {ι : Type*} {S : Set (Vec ι)}

def slack (d : Demand ι) : Slack ι :=
  (d.1,fun i => ((d.1 : ℤ) + d.2 i).toNat,fun i => ((d.1 : ℤ) - d.2 i).toNat)

def valid (S : Set (Vec ι)) (d : Demand ι) : Prop :=
  0 < d.1 ∧ Reach S d.2 ∧ Fits d.1 d.2

def bounds (S : Set (Vec ι)) : Set (Slack ι) := slack '' {d | valid S d}

def test (S : Set (Vec ι)) : Set (Demand ι) :=
  {d | valid S d ∧ Minimal (fun z => z ∈ bounds S) (slack d)}

theorem slack_fits {a d : Demand ι} (ha : valid S a) (hd : valid S d)
    (h : slack a ≤ slack d) : Fits (d.1 - a.1) (d.2 - a.2) := by
  intro i
  have z : a.1 ≤ d.1 := h.1
  have lo := h.2.1 i
  have hi := h.2.2 i
  have := ha.2.2 i
  have := hd.2.2 i
  simp only [slack] at lo hi
  rw [Pi.sub_apply]
  omega

theorem zero_only {x : Vec ι} (h : Fits 0 x) : x = 0 := by
  funext i
  have := h i
  simp only [Pi.zero_apply]
  omega

theorem slack_inj : Set.InjOn slack (test S) := by
  intro a ha d hd eq
  have e : a.1 = d.1 := congrArg (fun t : Slack ι => t.1) eq
  have f := slack_fits ha.1 hd.1 eq.le
  rw [e, Nat.sub_self] at f
  exact Prod.ext e (sub_eq_zero.mp (zero_only f)).symm

theorem test_finite [Finite ι] : (test S).Finite := by
  have h : (slack '' test S).Finite := by
    apply (WellQuasiOrderedLE.finite_of_isAntichain
      (setOfPred_minimal_antichain (fun z => z ∈ bounds S))).subset
    rintro _ ⟨d,hd,rfl⟩
    exact hd.2
  exact h.of_finite_image slack_inj

theorem find_test {d : Demand ι} [Finite ι] (h : valid S d) :
    ∃ a ∈ test S, slack a ≤ slack d := by
  obtain ⟨e,le,he⟩ := exists_minimal_le_of_wellFoundedLT
    (fun z => z ∈ bounds S) (slack d) ⟨d,h,rfl⟩
  obtain ⟨a,ha,ea⟩ := he.1
  exact ⟨a, ⟨ha,ea.symm ▸ he⟩, ea.trans_le le⟩

end UniversalSource
end KSFinal
