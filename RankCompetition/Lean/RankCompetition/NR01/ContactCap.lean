module

public import RankCompetition.NR01.ContactRun

/-! Every nonnegative projected slack sequence has at most three
consecutive entries below the first positive slack of the regular polygon.
A point witnessing an open interval between two consecutive visibility
directions must lie in one of these three caps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic

variable {n : ℕ} [NeZero n] {x y i : Fin n}

def radius (n : ℕ) := 2*cos (2*theta n)

omit [NeZero n] in
theorem radius_ge (hn : 7 ≤ n) : 1 ≤ radius n := by
  have ht := positive_step (show 0 < n by omega)
  have hπ := full_turn (show 0 < n by omega)
  have ha : 2*theta n < π/3 := by
    have hh := mul_lt_mul_of_pos_right (show (6:ℝ) < n by exact_mod_cast (by omega : 6 < n)) ht
    linarith
  have he := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith : π/3 ≤ π) ha
  rw [cos_pi_div_three] at he
  unfold radius
  linarith

structure Profile (s : Fin n → ℝ) : Prop where
  size : 7 ≤ n
  nonneg : ∀ i, 0 ≤ s i
  trace : ∀ i, s (i-1) + s (i+1) = mass n + radius n * s i

variable {s : Fin n → ℝ}

def level (s : Fin n → ℝ) (x : Fin n) := s x - mass n

theorem Profile.lifted (h : Profile s) (u : Fin n) :
    radius n * level s (u+1) ≤ level s u + level s (u+1+1) := by
  have he := h.trace (u+1)
  rw [add_sub_cancel_right] at he
  have hm : 0 < mass n := trace_pos (by have := h.size; omega)
  unfold level
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr (radius_ge h.size)) hm.le]

theorem Profile.chain (h : Profile s) (hx : level s x < 0) (t : ℕ) (ht : 2*(t+1) ≤ n) :
    level s (walk x (t+1)) * sin (2*(t:ℝ)*theta n) >
      level s (walk x t) * weight n t := by
  have hn := h.size
  induction t with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,sin_zero,walk]
    exact mul_neg_of_neg_of_pos hx (weight_pos (by omega))
  | succ t ih =>
    have hi := ih (by omega)
    have hu : 0 < weight n t := weight_pos (by omega)
    have hrec : sin (2*(t:ℝ)*theta n) + weight n (t+1) = radius n * weight n t := by
      unfold weight radius
      push_cast
      let a := 2*((t:ℝ)+1)*theta n
      rw [show 2*(t:ℝ)*theta n = a-2*theta n by dsimp [a];ring,
        show 2*((t:ℝ)+1+1)*theta n = a+2*theta n by dsimp [a];ring,sin_sub,sin_add]
      dsimp [a]
      ring
    have hg := mul_le_mul_of_nonneg_right (h.lifted (walk x t)) hu.le
    have he := congrArg (fun v : ℝ => v * level s (walk x t+1)) hrec
    rw [walk] at hi
    change level s (walk x t+1+1) * sin (2*((t+1:ℕ):ℝ)*theta n) >
      level s (walk x t+1) * weight n (t+1)
    push_cast
    change level s (walk x t+1+1) * weight n t >
      level s (walk x t+1) * weight n (t+1)
    linarith only [hi,hg,he]

theorem Profile.crossing (h : Profile s) (hx : s x < mass n) (hy : mass n ≤ s (x+1))
    (t : ℕ) (ht : 2*(t+1) ≤ n) : mass n ≤ s (walk x (t+1)) := by
  induction t with
  | zero => exact hy
  | succ t ih =>
    have he := h.chain (sub_neg.mpr hx : level s x < 0) (t+1) ht
    have hi : 0 ≤ level s (walk x (t+1)) := sub_nonneg.mpr (ih (by omega))
    have hp := (mul_nonneg hi (weight_nonneg (by omega))).trans he.le
    have hs : 0 < sin (2*((t+1:ℕ):ℝ)*theta n) := by
      push_cast
      exact weight_pos (s:=t) (by omega)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp hs)

theorem Profile.four (h : Profile s) (hx : s x < mass n) :
    mass n ≤ s (x+1+1+1) := by
  have ha := h.trace (x+1)
  have hb := h.trace (x+1+1)
  rw [add_sub_cancel_right] at ha hb
  nlinarith only [ha,hb,hx,mul_nonneg (sub_nonneg.mpr (radius_ge h.size))
    (add_nonneg (h.nonneg (x+1)) (h.nonneg (x+1+1)))]

theorem walk_shift (x : Fin n) (t : ℕ) :
    walk x (t+1) = walk (x+1) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· + (1:Fin n)) ih

theorem walk_val (x : Fin n) (t : ℕ) (ht : t < n) : (walk x t - x).val = t := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    rw [walk,show walk x t + 1 - x = walk x t - x + 1 by abel,Fin.val_add,ih (by omega),
      Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt ht]

theorem walk_to (x y : Fin n) : walk x (y-x).val = y :=
  sub_left_inj.mp (Fin.ext (walk_val _ _ (y-x).isLt))

theorem Profile.apart (h : Profile s) (hx : s x < mass n) (t : ℕ)
    (hl : 3 ≤ t) (hu : 2*t ≤ n) : mass n ≤ s (walk x t) := by
  by_cases h₁ : mass n ≤ s (x+1)
  · rw [show t=t-1+1 by omega]
    exact h.crossing hx h₁ _ (by omega)
  by_cases h₂ : mass n ≤ s (x+1+1)
  · rw [show t=t-2+1+1 by omega,walk_shift]
    exact h.crossing (lt_of_not_ge h₁) h₂ _ (by omega)
  rw [show t=t-3+1+1+1 by omega,walk_shift,walk_shift]
  exact h.crossing (lt_of_not_ge h₂) (h.four hx) _ (by omega)

theorem Profile.near (h : Profile s) (hx : s x < mass n) (hy : s y < mass n) :
    y = x ∨ y = x+1 ∨ y = x+1+1 ∨ x = y+1 ∨ x = y+1+1 := by
  have nearby (a b : Fin n) (ha : s a < mass n) (hb : s b < mass n)
      (hu : 2*(b-a).val ≤ n) : b = a ∨ b = a+1 ∨ b = a+1+1 := by
    have ht : (b-a).val < 3 := by
      by_contra! he
      have hw := h.apart ha _ he hu
      rw [walk_to] at hw
      exact hb.not_ge hw
    have hw := walk_to a b
    rcases (show (b-a).val=0 ∨ (b-a).val=1 ∨ (b-a).val=2 by omega) with he|he|he
    · rw [he] at hw
      exact .inl hw.symm
    · rw [he] at hw
      exact .inr (.inl hw.symm)
    rw [he] at hw
    exact .inr (.inr hw.symm)
  by_cases hu : 2*(y-x).val ≤ n
  · rcases nearby x y hx hy hu with a|b|c <;> tauto
  have he : (x-y).val = n-(y-x).val := by
    rw [show x-y = 0-(y-x) by abel,Fin.val_sub,Fin.val_zero,add_zero,
      Nat.mod_eq_of_lt (by omega)]
  rcases nearby y x hy hx (by omega) with a|b|c
  · exact .inl a.symm
  · exact .inr (.inr (.inr (.inl b)))
  exact .inr (.inr (.inr (.inr c)))

theorem Profile.no_four (h : Profile s) (hx : s x < mass n) :
    mass n ≤ s (x+1+1+1+1) := by
  by_contra! hh
  have hn := h.size
  have hne (a b : ℕ) (ha : a < n) (hb : b < n) (he : a ≠ b) :
      walk x a ≠ walk x b := by
    intro e
    have ht := congrArg (fun p => (p-x).val) e
    exact he (by simpa only [walk_val _ _ ha,walk_val _ _ hb] using ht)
  rcases h.near hx hh with h₀|h₁|h₂|h₃|h₄
  · exact hne 4 0 (by omega) (by omega) (by decide) h₀
  · exact hne 4 1 (by omega) (by omega) (by decide) h₁
  · exact hne 4 2 (by omega) (by omega) (by decide) h₂
  · exact hne 0 5 (by omega) (by omega) (by decide) h₃
  exact hne 0 6 (by omega) (by omega) (by decide) h₄

theorem Profile.arc (h : Profile s) :
    ∃ e : Fin n, ∀ x, s x < mass n → x = e ∨ x = e+1 ∨ x = e+1+1 := by
  have begin_at (e : Fin n) (he : s e < mass n) (h₁ : mass n ≤ s (e-1))
      (h₂ : mass n ≤ s (e-1-1)) :
      ∀ x, s x < mass n → x = e ∨ x = e+1 ∨ x = e+1+1 := by
    intro u hu
    rcases h.near he hu with a|b|c|d|f
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr c)
    · rw [d,add_sub_cancel_right] at h₁
      exact (hu.not_ge h₁).elim
    rw [f,add_sub_cancel_right,add_sub_cancel_right] at h₂
    exact (hu.not_ge h₂).elim
  by_cases hn : ∃ x, s x < mass n
  · obtain ⟨u,hu⟩ := hn
    have h₃ : mass n ≤ s (u-1-1-1) := by
      by_contra! hz
      have he := h.four hz
      simp only [sub_add_cancel] at he
      exact hu.not_ge he
    by_cases hb : s (u-1-1) < mass n
    · refine ⟨_,begin_at _ hb h₃ ?_⟩
      by_contra! hz
      have he := h.no_four hz
      simp only [sub_add_cancel] at he
      exact hu.not_ge he
    by_cases ha : s (u-1) < mass n
    · exact ⟨_,begin_at _ ha (le_of_not_gt hb) h₃⟩
    exact ⟨u,begin_at u hu (le_of_not_gt ha) (le_of_not_gt hb)⟩
  exact ⟨0,fun x hx => (hn ⟨x,hx⟩).elim⟩

end RankCompetition.NR01.ContactTrace
