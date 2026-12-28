module

public import LogRank.JetSchur

/-! Concatenation has one output when it fits, with at most d+1 factorizations per word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem merge_good (w u v : Key Z d) (h : u.val.length + v.val.length ≤ d)
    [DecidableEq (Key Z d)] :
    merge Z d w (u,v) = if w = append u v h then 1 else 0 := by
  by_cases he : w = append u v h
  · rw [ite_eq_left he,he]
    exact merge_one _ _ _ rfl
  rw [ite_eq_right he]
  exact merge_zero _ _ _ fun hq => he (Subtype.ext hq)

theorem merge_too_long (w u v : Key Z d) (h : d < u.val.length + v.val.length) :
    merge Z d w (u,v) = 0 := by
  apply merge_zero
  intro he
  have h' := w.property
  rw [he,List.length_append] at h'
  exact h.not_ge h'

theorem merge_left (w v : Key Z d) [DecidableEq (Key Z d)] :
    merge Z d w (empty Z d,v) = if w = v then 1 else 0 := by
  rw [merge_good _ _ _ (show 0 + v.val.length ≤ d by simpa using v.property)]
  rfl

theorem merge_right (w u : Key Z d) [DecidableEq (Key Z d)] :
    merge Z d w (u,empty Z d) = if w = u then 1 else 0 := by
  have h : u.val.length + (empty Z d).val.length ≤ d := by
    simpa [empty] using u.property
  rw [merge_good _ _ _ h,show append u (empty Z d) h = u by
    apply Subtype.ext; exact List.append_nil _]

variable [Fintype Z]

theorem merge_read (a b : Key Z d) (h : a.val.length + b.val.length ≤ d)
    (f : Key Z d → ℝ) :
    (∑ i, merge Z d i (a,b) * f i) = f (append a b h) := by
  classical
  simp [merge_good _ _ _ h,ite_mul]

theorem merge_eval (z : Z → ℝ) (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    ((merge Z d)ᵀ *ᵥ eval z) (a,b) = eval z a * eval z b := by
  exact (merge_read a b h _).trans (eval_append z a b h)

theorem merge_col (p : Key Z d × Key Z d) :
    ∑ i, merge Z d i p ≤ 1 := by
  classical
  obtain ⟨a,b⟩ := p
  rcases le_or_gt (a.val.length + b.val.length) d with h|h
  · simp [merge_good _ _ _ h]
  simp [merge_too_long _ _ _ h]

theorem merge_row (w : Key Z d) :
    ∑ p, merge Z d w p ≤ (d:ℝ)+1 := by
  classical
  let T := (univ : Finset (Key Z d × Key Z d)).filter
    fun p => w.val = p.1.val ++ p.2.val
  have hh : T.card ≤ (univ : Finset (Fin (d+1))).card := by
    apply card_le_card_of_injOn fun p : Key Z d × Key Z d =>
      (⟨p.1.val.length,Nat.lt_succ_of_le p.1.property⟩ : Fin (d+1))
    · exact fun _ _ => mem_univ _
    intro a ha b hb he
    have hs := List.append_inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      (congrArg Fin.val he)
    exact Prod.ext (Subtype.ext hs.1) (Subtype.ext hs.2)
  rw [card_univ,Fintype.card_fin] at hh
  simp only [merge,of_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

theorem merge_bound (x : Key Z d × Key Z d → ℝ) :
    test (merge Z d) x ≤ ((d:ℝ)+1) * (x ⬝ᵥ x) := by
  simpa only [mul_one] using schur_test merge_nonneg merge_row merge_col (by positivity) x

theorem merge_transpose_bound (x : Key Z d → ℝ) :
    test (merge Z d)ᵀ x ≤ ((d:ℝ)+1) * (x ⬝ᵥ x) := by
  simpa only [mul_one] using schur_transpose merge_nonneg merge_row merge_col (by norm_num) x

end LogRank.Jet
