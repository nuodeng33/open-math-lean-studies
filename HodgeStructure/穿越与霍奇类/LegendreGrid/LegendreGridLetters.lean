import LegendreGridRigid

namespace LegendreGrid

open Matrix

variable {p : ℕ} [Fact p.Prime]

def signed (x r : ℤ) := if x < 0 then -r else r

theorem sign_back (x : ℤ) : signed x (x.natAbs : ℤ) = x := by
  unfold signed
  split <;> omega

theorem sign_inj (x : ℤ) : Function.Injective (signed x) := by
  intro a b h
  unfold signed at h
  split at h <;> omega

noncomputable def table (x : ZMod p → ℤ) (i : ZMod p) : Option (ZMod p) → ℤ
  | none => -second (ZMod p) i 0
  | some j => signed (x j) (first (ZMod p) i j)

omit [Fact p.Prime] in
def counts (x : ZMod p → ℤ) (q : ℕ) : Option (ZMod p) → ℕ
  | none => q
  | some j => (x j).natAbs

def balanced {F I : Type*} [Fintype I] (A : F → I → ℤ) (c : I → ℕ) : Prop :=
  ∀ i, ∑ j, A i j * (c j : ℤ) = 0

theorem entries (x : ZMod p → ℤ) (i : ZMod p) (j : Option (ZMod p)) :
    table x i j = 1 ∨ table x i j = -1 := by
  cases j with
  | none =>
    have := second_sign i 0
    rw [table]
    omega
  | some j =>
    have := first_sign i j
    rw [table, signed]
    split <;> omega

theorem read_table (x : ZMod p → ℤ) (c : Option (ZMod p) → ℕ) :
    balanced (table x) c ↔
      first (ZMod p) *ᵥ (fun j => signed (x j) (c (some j) : ℤ)) =
        (c none : ℤ) • (second (ZMod p)).col 0 := by
  unfold balanced
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Fintype.sum_option, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
  have he : ∑ j, table x i (some j) * (c (some j) : ℤ) =
      (first (ZMod p) *ᵥ (fun j => signed (x j) (c (some j) : ℤ))) i := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    simp only [table, signed]
    split <;> ring
  rw [he, table]
  constructor <;> intro h <;> linarith

theorem full_solution {x : ZMod p → ℤ} {q : ℕ}
    (hx : first (ZMod p) *ᵥ x = (q : ℤ) • (second (ZMod p)).col 0) :
    balanced (table x) (counts x q) := by
  rw [read_table]
  simp only [counts, sign_back]
  exact hx

end LegendreGrid
