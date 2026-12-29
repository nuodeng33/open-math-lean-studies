module

public import RankCompetition.NR01.GaleEightMenu

/-! Finite codes for the weak order of slopes and the sign comparisons. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

open Classify Bits

variable {r : ℕ}

def Colors (s : Label r → Bool) (m : ℕ) :=
  ∀ a b, s a = s b ↔ m.testBit a.val = m.testBit b.val

def Ties (t : Label r → ℝ) (d : ℕ) :=
  ∀ a b, a < b → (t a = t b ↔ d &&& interval a.val b.val = 0)

theorem writeBits (r : ℕ) (f : ℕ → Bool) :
    ∃ m : ℕ, m < 2^(r-1) ∧ ∀ i < (r-1), m.testBit i = f i := by
  let g (i : ℕ) : ℕ := if f i then 1 else 0
  have h (i : ℕ) (_ : i < (r-1)) : g i < 2^1 := by unfold g;split <;> decide
  refine ⟨vec 1 (r-1) g,by simpa using vec_lt h,?_⟩
  intro i hi
  have he := get_bit (by decide : 0 < 1) (vec 1 (r-1) g) i
  rw [get_vec h hi,one_mul,add_zero] at he
  rw [← he]
  unfold g
  cases f i <;> decide

theorem writeBits_colors (hr : 0 < r) (s : Label r → Bool) :
    ∃ m : ℕ, m < 2^(r-1) ∧ Colors s m := by
  let last : Label r := ⟨r-1,by omega⟩
  let f (i : ℕ) := if hi : i < r then Bool.xor (s ⟨i,hi⟩) (s last) else false
  obtain ⟨m,hm,he⟩ := writeBits r f
  have h (i : Label r) : m.testBit i.val = Bool.xor (s i) (s last) := by
    by_cases hi : i.val < (r-1)
    · rw [he _ hi]
      simp [f,i.isLt]
    have heq : i = last := Fin.ext (by change i.val = r-1;omega)
    subst i
    rw [bit_bound (w := r-1) hm (show r-1 ≤ last.val from le_rfl)]
    cases s last <;> decide
  refine ⟨m,hm,?_⟩
  intro i j
  rw [h,h]
  cases s i <;> cases s j <;> cases s last <;> decide

theorem writeBits_ties (t : Label r → ℝ) (ht : Monotone t) :
    ∃ d : ℕ, d < 2^(r-1) ∧ Ties t d := by
  let v (i : ℕ) := if hi : i < r then t ⟨i,hi⟩ else 0
  let f (i : ℕ) := decide (v i ≠ v (i+1))
  obtain ⟨d,hd,he⟩ := writeBits r f
  have hv (i : Label r) : v i.val = t i := by simp [v,i.isLt]
  have step (i : ℕ) (hi : i < (r-1)) :
      d.testBit i = false ↔ v i = v (i+1) := by
    rw [he _ hi]
    simp [f]
  refine ⟨d,hd,?_⟩
  intro a b hab
  rw [no_boundaries]
  constructor
  · intro h i ha hb
    rw [step i (by omega)]
    let x : Label r := ⟨i,by omega⟩
    let y : Label r := ⟨i+1,by omega⟩
    rw [show v i = t x from hv x,show v (i+1) = t y from hv y]
    exact le_antisymm (ht (show x ≤ y from Nat.le_succ i))
      ((ht (show y ≤ b from hb)).trans (h.ge.trans (ht (show a ≤ x from ha))))
  intro h
  have chain (k : ℕ) (ha : a.val ≤ k) (hb : k ≤ b.val) : v a.val = v k := by
    induction k,ha using Nat.le_induction with
    | base => rfl
    | succ k hl ih =>
      exact (ih (by omega)).trans ((step _ (by omega)).mp (h k hl (by omega)))
  rw [← hv a,← hv b]
  exact chain b.val (Fin.le_def.mp hab.le) le_rfl


end RankCompetition.NR01.Gale.Small
