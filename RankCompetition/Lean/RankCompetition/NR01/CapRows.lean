module

public import RankCompetition.NR01.CapClash
public import RankCompetition.NR01.CapNames

/-!
Any surviving pair lights one position in the required grid. A union of sound exclusion rectangles cannot light that position.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

variable {ns : List ℕ} {a j : ℕ}

theorem low_trim {m : ℕ} (ht : t < width) :
    hit t (trim m) ↔ hit t m := by
  rw [hit,trim,Nat.testBit_mod_two_pow,decide_eq_true ht,Bool.true_and]
  rfl

theorem base_at {x : ℕ} (ht : t < width) (hy : ns[j]? = some x) (get : ℕ → ℕ) :
    hit (t+j*width) (baseGrid get ns) ↔ hit t (get x) := by
  induction ns generalizing j with
  | nil => simp at hy
  | cons v vs ih =>
    change hit _ ((baseGrid get vs <<< width) ||| trim (get v)) ↔ _
    cases j with
    | zero =>
      simp at hy
      subst v
      rw [Nat.zero_mul,Nat.add_zero,hit,Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_false (show ¬ width ≤ t by omega),Bool.false_and,Bool.false_or]
      exact low_trim ht
    | succ j =>
      have hp : width ≤ t+(j+1)*width := by rw [Nat.succ_mul];omega
      have he : (trim (get v)).testBit (t+(j+1)*width) = false :=
        Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
          (Nat.pow_le_pow_right (by decide) hp))
      rw [hit,Nat.testBit_or,he,Nat.testBit_shiftLeft,decide_eq_true hp,
        Bool.true_and,Bool.or_false,Nat.succ_mul,← Nat.add_assoc,Nat.add_sub_cancel]
      exact ih hy

theorem needed_hit (ht : t < width) (hj : j < a) (hm : a < 128) (get : ℕ → ℕ)
    {x y : ℕ} (hx : ns[a]? = some x) (hy : ns[j]? = some y)
    (h₁ : hit t (get x)) (h₂ : hit t (get y)) :
    hit (t+j*width) (needed ns get a) := by
  simp only [needed,hx,Option.getD_some]
  rw [hit_both,rect_hit ht (hj.trans hm),base_at ht hy]
  refine ⟨h₂,h₁,?_⟩
  rw [hit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem row_excluded {es : List Event} (he : ∀ e ∈ es, Blocks t a j e) :
    ¬hit (t+j*width) (testRow es a) := by
  intro hz
  obtain ⟨e,hE,hr⟩ := hit_any.mp hz
  split at hr
  · exact he e hE (by assumption) hr
  exact unhit_zero hr

theorem row_failure {es : List Event} {lo n : ℕ}
    (he : ∀ e ∈ es, Blocks t a j e) (ht : t < width) (hj : j < a) (hm : a < 128)
    (get : ℕ → ℕ) {x y : ℕ} (hx : ns[a]? = some x) (hy : ns[j]? = some y)
    (h₁ : hit t (get x)) (h₂ : hit t (get y)) (hl : lo ≤ a) (hr : a < lo+n)
    (hc : scanRows ns get es lo n) : False := by
  have hg := List.all_eq_true.mp hc a (by rw [List.mem_range'_1];exact ⟨hl,hr⟩)
  have hy' := needed_hit ht hj hm get hx hy h₁ h₂
  have hh : hit (t+j*width) (testRow es a &&& needed ns get a) := by
    rw [show testRow es a &&& needed ns get a = needed ns get a from beq_iff_eq.mp hg]
    exact hy'
  exact row_excluded he (hit_both.mp hh).1

end RankCompetition.NR01.Odd.Ten.Verify
