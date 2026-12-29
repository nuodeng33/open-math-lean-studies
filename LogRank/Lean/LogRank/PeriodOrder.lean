module

public import LogRank.ShrinkBounds
public import LogRank.SampleAverage

/-! An ordered expansion of powers that keeps the original order of the matrix factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


def chain (M : A → Matrix J J ℝ) : {k : ℕ} → (Fin k → A) → Matrix J J ℝ
  | 0, _ => 1
  | k+1, w => M (w 0) * chain M (fun i : Fin k => w i.succ)

theorem chain_sum (M : A → Matrix J J ℝ) (k : ℕ) :
    ∑ w : Fin k → A, chain M w = (∑ i, M i)^k := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => A)),Fintype.sum_prod_type,
      pow_succ']
    simp only [chain,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,ih,
      ← Finset.sum_mul]

omit [Fintype A] in
theorem chain_congr (M N : A → Matrix J J ℝ) (w : Fin k → A)
    (he : ∀ i, M (w i) = N (w i)) : chain M w = chain N w := by
  induction k with
  | zero => rw [chain,chain]
  | succ k ih =>
    rw [chain,chain,he 0]
    exact congrArg (fun v => N (w 0) * v)
      (ih (fun j => w j.succ) (fun j => he j.succ))

omit [Fintype A] in
theorem chain_cancel [Nonempty I] (F : I → A → Matrix J J ℝ) (j : A)
    (hz : ∑ i, F i j = 0) (he : ∀ a, a ≠ j → ∀ i, F i a = F (Classical.arbitrary I) a)
    (w : Fin k → A) (h : ∃! r, w r = j) :
    ∑ i, chain (F i) w = 0 := by
  induction k with
  | zero => obtain ⟨r,_⟩ := h; exact Fin.elim0 r
  | succ k ih =>
    let t (i : Fin k) := w i.succ
    by_cases h₀ : w 0 = j
    · have hh (i : I) : chain (F i) w =
          F i j * chain (F (Classical.arbitrary I)) t := by
        rw [chain,h₀]
        refine congrArg (F i j * ·) (chain_congr _ _ t (fun a => he _ ?_ i))
        exact fun ha => Fin.succ_ne_zero a (h.unique ha h₀)
      simp only [hh,← Finset.sum_mul,hz,zero_mul]
    have hu : ∃! r, t r = j := by
      obtain ⟨r,hr,hk⟩ := h
      cases r using Fin.cases with
      | zero => exact (h₀ hr).elim
      | succ r =>
        refine ⟨r,hr,?_⟩
        intro a ha
        exact Fin.succ_injective _ (hk a.succ ha)
    have hh (i : I) : chain (F i) w = F (Classical.arbitrary I) (w 0) * chain (F i) t := by
      rw [chain,he _ h₀]
    simp only [hh,← Finset.mul_sum,ih t hu,mul_zero]

end LogRank.Periods
