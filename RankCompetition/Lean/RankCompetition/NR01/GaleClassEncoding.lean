module

public import RankCompetition.NR01.GaleClassMarks

/-!
# Encoding sign comparisons and consecutive slope changes
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

def SameColors (s : Label → Bool) (m : ℕ) :=
  ∀ a b, s a = s b ↔ m.testBit a.val = m.testBit b.val

def SameTies (t : Label → ℝ) (d : ℕ) :=
  ∀ a b, a < b → (t a = t b ↔ d &&& interval a.val b.val = 0)

theorem encode (f : ℕ → Bool) :
    ∃ m : ℕ, m < 256 ∧ ∀ i < 8, m.testBit i = f i := by
  let g (i : ℕ) : ℕ := if f i then 1 else 0
  have h (i : ℕ) (_ : i < 8) : g i < 2^1 := by unfold g;split <;> decide
  refine ⟨vec 1 8 g,vec_lt h,?_⟩
  intro i hi
  have he := get_bit (by decide : 0 < 1) (vec 1 8 g) i
  rw [get_vec h hi,one_mul,add_zero] at he
  rw [← he]
  unfold g
  cases f i <;> decide

theorem encode_colors (s : Label → Bool) :
    ∃ m : ℕ, m < 256 ∧ SameColors s m := by
  let f (i : ℕ) := if hi : i < 9 then Bool.xor (s ⟨i,hi⟩) (s 8) else false
  obtain ⟨m,hm,he⟩ := encode f
  have h (i : Label) : m.testBit i.val = Bool.xor (s i) (s 8) := by
    by_cases hi : i.val < 8
    · rw [he _ hi]
      simp [f,i.isLt]
    have heq : i = 8 := Fin.ext (by change i.val = 8;omega)
    subst i
    rw [bit_bound (w := 8) hm (by decide)]
    cases s 8 <;> decide
  refine ⟨m,hm,?_⟩
  intro i j
  rw [h,h]
  cases s i <;> cases s j <;> cases s 8 <;> decide

theorem no_boundaries (a b d : ℕ) : d &&& interval a b = 0 ↔
    ∀ i, a ≤ i → i < b → d.testBit i = false := by
  constructor
  · intro h i hi hl
    have he := congrArg (fun x : ℕ => x.testBit i) h
    simp only [Nat.testBit_and,(interval_iff a b i).mpr ⟨hi,hl⟩,Bool.and_true] at he
    simpa using he
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : a ≤ i ∧ i < b
  · simp [h i hi.1 hi.2]
  have hz := Bool.eq_false_iff.mpr (mt (interval_iff a b i).mp hi)
  simp [hz]

theorem encode_ties (t : Label → ℝ) (ht : Monotone t) :
    ∃ d : ℕ, d < 256 ∧ SameTies t d := by
  let v (i : ℕ) := if hi : i < 9 then t ⟨i,hi⟩ else 0
  let f (i : ℕ) := decide (v i ≠ v (i+1))
  obtain ⟨d,hd,he⟩ := encode f
  have hv (i : Label) : v i.val = t i := by simp [v,i.isLt]
  have step (i : ℕ) (hi : i < 8) :
      d.testBit i = false ↔ v i = v (i+1) := by
    rw [he _ hi]
    simp [f]
  refine ⟨d,hd,?_⟩
  intro a b hab
  rw [no_boundaries]
  constructor
  · intro h i ha hb
    rw [step i (by omega)]
    let x : Label := ⟨i,by omega⟩
    let y : Label := ⟨i+1,by omega⟩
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

theorem marked_spoke {s : Label → Bool} {t : Label → ℝ} {m d : ℕ}
    (hm : m < 256) (hd : d < 256) (hc : SameColors s m) (he : SameTies t d)
    {U : Face} (h : Spoke s t U) :
    ∃ i < 120, unpack (raw i) = U ∧ (choices m d).testBit (10*i) = true := by
  rcases h with ⟨a,b,hab,ht,hs,rfl⟩ | ⟨a,b,c,hab,hbc,h₁,h₂,h₃,h₄,rfl⟩
  · have hu := duo_slot hab
    exact ⟨_,hu.lt,by rw [hu.code,duo_eq],
      pair_hit hm hd hab (mt (hc _ _).mpr hs) ((he _ _ hab).mp ht)⟩
  have hu := trio_slot hab hbc
  exact ⟨_,hu.lt,by rw [hu.code,trio_eq],
    triple_hit hm hd hab hbc (mt (hc _ _).mpr h₃) (mt (hc _ _).mpr h₄)
      (mt (he _ _ hab).mpr h₁.ne) (mt (he _ _ hbc).mpr h₂.ne)⟩


end Classify

end RankCompetition.NR01.Gale
