import GramRead
import LetterDual

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

/-- Sum of the normalized boundary readings in orders 1 through n. -/
def score (z : X → Z → ℝ) (c : X → ℝ) (r : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (r^(j+1))^2 *
    ∑ i, ∑ l, c i * c l * reading j (z i) (z l) 0

theorem score_eq (z : X → Z → ℝ) (c : X → ℝ) (r : ℝ) (n : ℕ) :
    score z c r n = en (joinRows z c n n r) := by
  rw [join_en z c le_rfl]
  simp only [score, reading_eq, zero_add, total, layer]

theorem pair_rows (z : X → Z → ℝ) (c : X → ℝ) (r : ℝ) {p : Key Z d → ℝ}
    (hp : p (Jet.empty _ _) = 0) (hd : DegreeLE p k) :
    joinRows z c d k r ⬝ᵥ p = ∑ i, c i*(Jet.eval (r • z i) ⬝ᵥ p) := by
  rw [joinRows,sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct,smul_eq_mul,LetterCost.row,sub_dotProduct,one_dot,hp,sub_zero,
    trimEval_dot _ hd]

/-- Exact fourth-power price criterion with the original word evaluation.
The assumptions on p supply a feasible unpriced signal. -/
theorem refit_iff (z : X → Z → ℝ) (x : X) (hz : z x = 0)
    (p : Key Z d → ℝ) (hp : p (Jet.empty _ _) = 0)
    (hd : d ≤ n) (a : ℝ) (hb : b ≠ 0) (hC : 0 ≤ C) :
    (∃ g : Key Z n → ℝ,
      (∀ i, Jet.eval (b • z i) ⬝ᵥ g = Jet.eval (a • z i) ⬝ᵥ p) ∧ en g^2 ≤ C) ↔
    ∀ c : X → ℝ, (∑ i, c i*(Jet.eval (a • z i) ⬝ᵥ p))^4 ≤
      C * (score z c b n)^2 := by
  have hp' : DegreeLE p d := fun w hw => False.elim (hw.not_ge w.property)
  constructor
  · rintro ⟨g,hg,hcost⟩ c
    have h₀ := hg x
    rw [hz,smul_zero,smul_zero,eval_zero,eval_zero,one_dot,one_dot,hp] at h₀
    have hg' : DegreeLE g n := fun w hw => False.elim (hw.not_ge w.property)
    have he := pair_rows z c b h₀ hg'
    simp_rw [hg] at he
    rw [← he,score_eq,show 4 = 2 * 2 from rfl,pow_mul]
    have h := pow_le_pow_left₀ (sq_nonneg _) (Angle.cs (joinRows z c n n b) g) 2
    rw [mul_pow,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))
  · intro h
    obtain ⟨g,c,hg,ht,he⟩ := fit_span z hp hd hp' a b hb
    refine ⟨g,hg,?_⟩
    rw [pair_rows z c a hp hp'] at he
    have hm := h c
    rw [← he,score_eq,← ht,show 4 = 2 * 2 from rfl,pow_mul,pow_two (en g ^ 2)] at hm
    rcases (en_nn g).eq_or_lt with e|e
    · simpa [← e] using hC
    exact le_of_mul_le_mul_right hm (sq_pos_of_pos e)

end BoundaryGram
end
