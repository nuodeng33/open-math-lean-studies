import DawnMoment
import DawnLegal

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {n : ℕ}

def threshold (b : Bool) : ℤ := if b then 3 else 0

theorem trio_full (hn : 4 ≤ n) (b : Bool) (a : trio → ZMod (3^n) → ℤ)
    (ha : ∀ i, shortWord (a i)) :
    trioWords a ∈ localRows (trioSpace (3^n) b) 2 ↔
      (∀ i, a i = a none) ∧ twoJets (threshold b) (total (a none)) (torque (a none)) := by
  have hg : actionPoly b = 9-C (threshold b)*(X+1) := by
    cases b <;> simp [threshold,actionPoly]
    ring
  refine (trio_test hn b a ha).trans ?_
  rw [hg,read_moments]

def occupied {h : ℕ} [NeZero h] (z : ZMod h → ℤ) := (univ.filter fun j => z j ≠ 0).card

theorem total_bound {h : ℕ} [NeZero h] {z : ZMod h → ℤ} (hz : shortWord z) :
    -(occupied z:ℤ) ≤ total z ∧ total z ≤ (occupied z:ℤ) := by
  let s := univ.filter fun j => z j ≠ 0
  have he : total z = ∑ j ∈ s, z j := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro j hj hjs
    simpa [s] using hjs
  have hu : ∑ j ∈ s, z j ≤ ∑ _ ∈ s, (1:ℤ) := sum_le_sum fun j _ => (hz j).2
  have hl : ∑ _ ∈ s, (-1:ℤ) ≤ ∑ j ∈ s, z j := sum_le_sum fun j _ => (hz j).1
  rw [he]
  simpa [occupied,s] using And.intro hl hu

theorem no_early (hn : 4 ≤ n) (a : trio → ZMod (3^n) → ℤ)
    (ha : ∀ i, shortWord (a i)) (hs : occupied (a none) < 9) :
    trioWords a ∈ localRows (trioSpace (3^n) false) 2 ↔
    trioWords a ∈ localRows (trioSpace (3^n) true) 2 := by
  rw [trio_full hn _ _ ha,trio_full hn _ _ ha]
  apply and_congr_right
  intro _
  have := total_bound (ha none)
  simp only [twoJets,threshold,Bool.false_eq_true,ite_false,ite_true]
  constructor <;> rintro ⟨m,l,he,ht⟩ <;> exact ⟨0,l,by omega,by omega⟩

end
end LocalArity
