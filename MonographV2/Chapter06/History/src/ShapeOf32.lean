import RestoredHistories56

/-! Combinatorial content of the surviving histories at degree 56.
    GateWord stores the latest product at the head. Thus the tail is
    exactly the prefix available when the indicated product is made. -/
namespace MF25.ChapterSix.EightFlags
open StructureCompetition.PencilSelection RealHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def headPairs (l : GateWord) : Finset (ℕ × ℕ) :=
  (l.map (fun g => (g.1,g.2.1))).toFinset

def predecessor (l : GateWord) (n : ℕ) : ℕ :=
  ((gatePivots l).filter (· < n)).sup id

/-- The largest degree of a cross term with exactly one head
    replaced by an earlier strictly lower pivot. -/
def ordinaryDegree (l : GateWord) (a b : ℕ) : ℕ :=
  max (predecessor l a + b) (a + predecessor l b)

def respectsHeads : GateWord → Bool
  | [] => true
  | (a,b,z)::l =>
    respectsHeads l && decide (b ≤ a ∧
      (if (a,b) ∈ headPairs l then z ≤ ordinaryDegree l a b ∧ z < a+b else z = a+b))

def deeper : GateWord → Bool
  | [] => false
  | (a,b,z)::l =>
    deeper l || decide ((a,b) ∈ headPairs l ∧ z < ordinaryDegree l a b)

theorem literal_profile :
    listed32.card = 32 ∧
    (∀ l ∈ listed32, l.length = 8 ∧ (headPairs l).card = 7 ∧
      (∀ z ∈ gatePivots l, z ≤ 56) ∧ respectsHeads l = true) ∧
    (listed32.filter (fun l => deeper l = true)).card = 9 ∧
    (listed32.filter (fun l => deeper l = false)).card = 23 := by
  decide +kernel

#print axioms literal_profile
end MF25.ChapterSix.EightFlags
