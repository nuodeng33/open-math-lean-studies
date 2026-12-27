module

public import LogRank.EntropyTerms

/-! The exact entropy charge of a rectangle and the cost of splitting
either of its sides into two disjoint children. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

open scoped Classical in
def flag (S : Finset X) (T : Finset Y) (x : X) (y : Y) :=
  if x ∈ S ∧ y ∈ T then (1:ℝ) else 0

def work (w : ℝ) (d : ℕ) := w * (d * Real.log 2 - Real.log w)

variable {S : Finset X} {T : Finset Y} {z w : ℝ}

omit [Nonempty X] in
theorem Law.weight_range (hp : Law p) (S : Finset X) :
    weight p S ∈ Set.Icc (0:ℝ) 1 := by
  have hn := sum_nonneg (s := S) (fun i _ => hp.pos i)
  refine ⟨_root_.div_nonneg hn (by positivity),?_⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := p) (subset_univ S) (fun i _ _ => hp.pos i)
  rw [hp.total] at he
  exact div_le_one_of_le₀ he (by positivity)

theorem Pays.flag (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y) (S : Finset X) (T : Finset Y) :
    Pays p q (Signal.flag S T) (work (weight p S * weight q T) 0) := by
  classical
  by_cases hs : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs]
    rw [show Signal.flag (∅ : Finset X) T = 0 by funext i j; simp [Signal.flag]]
    simpa [work,weight] using Pays.zero p q
  by_cases ht : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ht]
    rw [show Signal.flag S (∅ : Finset Y) = 0 by funext i j; simp [Signal.flag]]
    simpa [work,weight] using Pays.zero p q
  have ha := weight_pos h hs
  have hb := weight_pos k ht
  have he : Signal.flag S T =
      (weight p S * weight q T) • atom p q (onSet p S) (onSet q T) := by
    funext x y
    simp only [Signal.flag,atom,pair,Pi.smul_apply,Pi.div_apply,smul_eq_mul,onSet]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ T
      · simp only [hx,hy,and_self,ite_true]
        field_simp [(h x).ne',(k y).ne']
      simp [hy]
    simp [hx]
  rw [he]
  have hz := Pays.term (p := p) (q := q) (condition_law h hs)
    (condition_law k ht) (mul_pos ha hb).le
  rw [condition_relative h hs,condition_relative k ht] at hz
  simpa [work,Real.log_mul ha.ne' hb.ne',neg_add,add_comm] using hz

theorem portion {m : ℝ} (hw : 0 ≤ w) (hm : 0 < m) :
    w * (-Real.log w + Real.log m) ≤ m-w := by
  rcases hw.eq_or_lt with hw|hw
  · rw [← hw,zero_mul,sub_zero]
    exact hm.le
  rw [add_comm,← sub_eq_add_neg,← Real.log_div hm.ne' hw.ne']
  exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hw)) hw.le).trans_eq
    (by rw [mul_sub,mul_div_cancel₀ _ hw.ne',mul_one])

theorem work_split (hw : 0 ≤ w) (hz : 0 ≤ z) (d : ℕ) :
    work w d + work z d ≤ work (w+z) (1+d) := by
  rcases (add_nonneg hw hz).eq_or_lt with he|he
  · rw [show w = 0 by linarith,show z = 0 by linarith]
    simp [work]
  have ha : 0 < (w+z)/2 := by positivity
  have ht := add_le_add (portion hw ha) (portion hz ha)
  rw [Real.log_div he.ne' (by norm_num)] at ht
  unfold work
  push_cast
  linarith only [ht]

theorem work_mono (hw : 0 ≤ w) {a d : ℕ} (ha : a ≤ d) :
    work w a ≤ work w d :=
  mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (Real.log_nonneg (by norm_num))) le_rfl) hw

end LogRank.Signal
