module

public import RankCompetition.NR01.GaleEightMachine
public import RankCompetition.NR01.GaleEightPool

/-! Agreement of the arithmetic search with the signed cut test. Each
coordinate of the transition table is checked against the roster. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Path

def view (s : Run.Frame) : Node := ⟨s.last,s.live,s.seen,s.twice⟩

def matchesRow (b : Run.Board) (e : Table) (i j : ℕ) :=
  let a := Run.arc b i j
  let h := e i j
  Run.first a == h.first && Run.second a == h.second && Run.covered a == h.contained

def agrees (b : Run.Board) (e : Table) (v : ℕ) :=
  b.col == columns e &&
    (List.range v).all (fun i => (List.range v).all (matchesRow b e i))

variable {b : Run.Board} {e : Table} {v i j k : ℕ} {s : Run.Frame}

theorem row_eq (h : agrees b e v) (hi : i < v) (hj : j < v) :
    let a := Run.arc b i j
    Run.first a = (e i j).first ∧ Run.second a = (e i j).second ∧
      Run.covered a = (e i j).contained := by
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
  have hx := List.all_eq_true.mp ht j (List.mem_range.mpr hj)
  simpa only [matchesRow,Bool.and_eq_true,beq_iff_eq,and_assoc] using hx

theorem safe_eq (h : agrees b e v) (hi : s.last < v) (hj : j < v) :
    Run.safe b s (Run.arc b s.last j) = remaining e (view s) j := by
  obtain ⟨ha,_,hc⟩ := row_eq h hi hj
  have he : b.col = columns e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  have hl : (e s.last j).first < 2^127 := by
    rw [← ha]
    exact Nat.mod_lt _ (by decide)
  unfold Run.safe
  rw [ha,hc,he]
  unfold remaining conflict
  simp only [view,Nat.mod_eq_of_lt hl]
  rfl

def step (b : Run.Board) (s : Run.Frame) (j : ℕ) :=
  let a := Run.arc b s.last j
  Run.move s j a (Run.safe b s a)

theorem step_eq (h : agrees b e v) (hi : s.last < v) (hj : j < v) :
    view (step b s j) = onward e (view s) j := by
  obtain ⟨ha,hb,_⟩ := row_eq h hi hj
  simp only [view,step,Run.move,ha,hb,safe_eq h hi hj]
  rfl

theorem read_zero (w : ℕ) (hj : j < 32) :
    Run.read ((w <<< 5) ||| j) 0 = j := by
  change (((w <<< 5) ||| j) >>> 0) % 2^5 = j
  rw [Nat.shiftRight_zero,Nat.or_mod_two_pow,Nat.mod_eq_of_lt (by exact hj : j < 2^5),
    Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.zero_or]

theorem read_next (w i : ℕ) (hj : j < 32) :
    Run.read ((w <<< 5) ||| j) (i+1) = Run.read w i := by
  have he : ((w <<< 5) ||| j) / 2^5 = w := by
    rw [Nat.or_div_two_pow,Nat.div_eq_of_lt (by exact hj : j < 2^5),
      Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide),Nat.or_zero]
  change Bits.get 5 _ (i+1) = Bits.get 5 _ i
  rw [Bits.get_succ,he]

theorem scan_true {f : ℕ → Bool} {fuel z : ℕ} (h : Run.scan f fuel z)
    (hj : z.testBit j) : f j := by
  induction fuel generalizing z with
  | zero =>
    simp only [Run.scan,beq_iff_eq] at h
    simp [h] at hj
  | succ n ih =>
    have hn : z ≠ 0 := by rintro rfl; simp at hj
    simp only [Run.scan,beq_iff_eq,hn,ite_false,Bool.and_eq_true] at h
    by_cases he : z.log2 = j
    · exact he ▸ h.1
    apply ih h.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [he,hj]

end Path

end RankCompetition.NR01.Gale.Small
