module

public import RankCompetition.NR01.GaleCatalogue
public import RankCompetition.NR01.GaleTree

/-!
A column is a subset of nine labels. A transition satisfies the column exactly when every label required by it belongs to at least one of the two supports.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

def forbidden (q x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => forbidden q x j ||| (if x.testBit j then 0 else q >>> (288*j))

def column (q m : ℕ) := gather 288 9 (q >>> m)

def readings (q x : ℕ) := forbidden q x 9 ^^^ (2^288 - 1)

def tape (z : Roster) (q : ℕ) : Table := fun i j =>
  let r := readings q (z.entry i ||| z.entry j)
  ⟨r % 2^127, (r >>> 128) % 2^127, (r >>> 256) % 2^32⟩

variable {q x y m n j : ℕ}

@[simp]
theorem in_unpack {i : Label} : i ∈ unpack x ↔ x.testBit i.val := by simp [unpack]

theorem unpack_join (x y : ℕ) : unpack (x ||| y) = unpack x ∪ unpack y := by
  ext
  simp [Nat.testBit_or]

theorem forbidden_clear : (forbidden q x n).testBit m = false ↔
    ∀ j < n, q.testBit (288*j+m) → x.testBit j := by
  induction n with
  | zero => simp [forbidden]
  | succ n ih =>
    rw [forbidden,Nat.testBit_or,Bool.or_eq_false_iff,ih, Nat.forall_lt_succ_right]
    split <;> simp_all [Nat.testBit_shiftRight]

theorem reading_iff (hm : m < 288) :
    (readings q x).testBit m = true ↔ unpack (column q m) ⊆ unpack x := by
  rw [readings,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hm,
    Bool.xor_true,Bool.not_eq_true',forbidden_clear]
  simp only [Finset.subset_iff,in_unpack,column]
  constructor
  · intro h i hi
    rw [gather_bit (by decide) i.isLt,Nat.testBit_shiftRight,add_comm m] at hi
    exact h i i.isLt hi
  intro h j hj he
  apply h (x:=⟨j,hj⟩)
  change (gather 288 9 (q >>> m)).testBit j = true
  rw [gather_bit (by decide) hj,Nat.testBit_shiftRight,add_comm m]
  exact he

end RankCompetition.NR01.Gale
