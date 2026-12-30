module

public import LogRank.TurnsUpper
public import LogRank.TurnsHard

/-! The least total budget of a single schedule at a prescribed length and rank cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

theorem one (r : ℕ) : Universal [r] r := by
  intro X Y _ _ f hr
  have h : Fintype.card (Set.range f) ≤ 2^r :=
    (row_card f).trans (Nat.pow_le_pow_right (by decide) (by rwa [matrix_eq] at hr))
  exact lead h (Set.rangeFactorization f) (fun i y _ => i.val y)
    (fun i => Play.done i.val (fun _ _ => rfl)) (fun _ _ => rfl)

theorem all_upper (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∃ l : List ℕ,
      l.length = k ∧ ((l.sum:ℝ)+1) ≤ C*((r:ℝ)+1)^((k:ℝ)⁻¹+ε) ∧ Universal l r := by
  by_cases h : 2 ≤ k
  · exact upper k h hε
  have he : k = 1 := by omega
  subst k
  refine ⟨1,one_pos,fun r => ⟨[r],rfl,?_,one r⟩⟩
  simp only [List.sum_singleton,Nat.cast_one,inv_one,one_mul]
  exact le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_le
    (by simp) (le_add_of_nonneg_right hε.le))

/-- A single schedule must work for every pair of input types and
every table. The output announcement is omitted from this minimum. -/
def price (k r : ℕ) := sInf {c : ℕ | ∃ l : List ℕ, l.length = k ∧ Universal l r ∧ l.sum = c}

theorem realizes (hk : 1 ≤ k) (r : ℕ) :
    ∃ l : List ℕ, l.length = k ∧ Universal l r ∧ l.sum = price k r := by
  obtain ⟨_,_,h⟩ := all_upper k hk (by norm_num : (0:ℝ) < 1)
  obtain ⟨l,hl,_,hu⟩ := h r
  exact Nat.sInf_mem (s:={c : ℕ | ∃ j : List ℕ, j.length = k ∧ Universal j r ∧ j.sum = c})
    ⟨_,l,hl,hu,rfl⟩

theorem price_le {l : List ℕ} (hl : l.length = k) (hu : Universal l r) :
    price k r ≤ l.sum :=
  Nat.sInf_le (s:={c : ℕ | ∃ j : List ℕ, j.length = k ∧ Universal j r ∧ j.sum = c})
    ⟨l,hl,hu,rfl⟩

end LogRank.Turns
