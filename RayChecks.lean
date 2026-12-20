module
public import MixedCoin
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! Supplemental §5. We check both orientations of every raw probe/training
line; repeated or rescaled rays need no duplicate-removal argument. -/
namespace MAIS.CoinLine.Mixed.Ray
variable {L : ℕ}

def h (L : ℕ) : ℤ := ((L+1)/2 : ℕ)
def sign (s : Bool) : ℤ := if s then 1 else -1
def zed (s : Bool) (i j : Datum L) : ℤ :=
  sign s * ((h L - p j)*(c i : ℤ) + ((p i : ℤ) - h L)*c j)
def rel (s : Bool) (i j : Datum L) : ℤ := max (zed s i j) 0
def sgn (j : Datum L) : ℤ := if p j < c j then 1 else -1
def A (s : Bool) (i : Datum L) : ℤ :=
  (L:ℤ) * ∑ j : Datum L, if j.1.val = 0 then rel s i j else 0
def C (s : Bool) (i : Datum L) : ℤ :=
  ∑ j : Datum L, sgn j * rel s i j

def check (L : ℕ) : Bool :=
  decide (∀ s : Bool, ∀ i : Datum L, A s i = 0 → C s i = 0 → ∀ j : Datum L, zed s i j ≤ 0)

def five (a c : ℤ) : Prop :=
  11*a = 4*(a-c) ∨ 25*a = 16*(a-c) ∨ 67*a = 48*(a-c) ∨
    29*a = 24*(a-c) ∨ 14*a = 13*(a-c)

instance (a c : ℤ) : Decidable (five a c) := by unfold five; infer_instance

def checkFour : Bool :=
  decide (∀ s : Bool, ∀ i : Datum 4, A s i > 0 → C s i ≤ 0 → five (A s i) (C s i))

set_option maxHeartbeats 2000000 in
theorem check_four : check 4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem five_four : checkFour = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem check_five : check 5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem check_eight : check 8 = true := by decide +kernel

def top (s : Bool) (i : Datum L) : Datum L :=
  (⟨0,by have := i.1.isLt; omega⟩,
    ⟨if s then 0 else L-1,by have := i.1.isLt; split <;> omega⟩)

theorem top_le {s : Bool} {i : Datum L} (ha : A s i = 0) : zed s i (top s i) ≤ 0 := by
  unfold A at ha
  have hl : 0 < (L:ℤ) := by have := i.1.isLt; omega
  have hs := (mul_eq_zero.mp ha).resolve_left hl.ne'
  have hn (j : Datum L) (_ : j ∈ Finset.univ) :
      0 ≤ (if j.1.val = 0 then rel s i j else 0) := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs (top s i) (Finset.mem_univ _)
  change rel s i (top s i) = 0 at hi
  exact (le_max_left _ _).trans_eq hi

def byRow (r : Fin 16) : Bool :=
  decide (∀ s : Bool, ∀ k : Fin 16, zed s (r,k) (top s (r,k)) ≤ 0 →
    C s (r,k) = 0 → ∀ j : Datum 16, zed s (r,k) j ≤ 0)

set_option maxHeartbeats 1400000

private theorem chk0 : byRow 0 = true := by decide +kernel
private theorem chk1 : byRow 1 = true := by decide +kernel
private theorem chk2 : byRow 2 = true := by decide +kernel
private theorem chk3 : byRow 3 = true := by decide +kernel
private theorem chk4 : byRow 4 = true := by decide +kernel
private theorem chk5 : byRow 5 = true := by decide +kernel
private theorem chk6 : byRow 6 = true := by decide +kernel
private theorem chk7 : byRow 7 = true := by decide +kernel
private theorem chk8 : byRow 8 = true := by decide +kernel
private theorem chk9 : byRow 9 = true := by decide +kernel
private theorem chk10 : byRow 10 = true := by decide +kernel
private theorem chk11 : byRow 11 = true := by decide +kernel
private theorem chk12 : byRow 12 = true := by decide +kernel
private theorem chk13 : byRow 13 = true := by decide +kernel
private theorem chk14 : byRow 14 = true := by decide +kernel
private theorem chk15 : byRow 15 = true := by decide +kernel

theorem check_sixteen : check 16 = true := by
  have hr (i : Fin 16) : byRow i = true := by
    fin_cases i
    · exact chk0
    · exact chk1
    · exact chk2
    · exact chk3
    · exact chk4
    · exact chk5
    · exact chk6
    · exact chk7
    · exact chk8
    · exact chk9
    · exact chk10
    · exact chk11
    · exact chk12
    · exact chk13
    · exact chk14
    · exact chk15
  unfold check
  apply decide_eq_true
  intro s i ha hc j
  have ht := hr i.1
  unfold byRow at ht
  exact of_decide_eq_true ht s i.2 (top_le ha) hc j

#print axioms check_sixteen
#print axioms check_four
#print axioms five_four
#print axioms check_eight
end MAIS.CoinLine.Mixed.Ray
