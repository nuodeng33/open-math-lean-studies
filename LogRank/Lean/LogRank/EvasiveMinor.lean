module

public import LogRank.EvasiveDescent

/-! Any smaller power of two inside the rank has a fully expensive minor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

omit [Fintype X] in
theorem columns (M : Matrix X Y ℝ) (hk : k ≤ M.rank) :
    ∃ e : Fin k ↪ Y, (M.submatrix id e).rank = k := by
  obtain ⟨c,hc,_⟩ := code_columns M
  let i : Fin k ↪ Fin M.rank := Fin.castLEEmb hk
  have ht : LinearIndependent ℝ (M.submatrix id (i.trans c)).col :=
    hc.comp i i.injective
  exact ⟨i.trans c,by rw [← finrank_span_range_col,finrank_span_eq_card ht,Fintype.card_fin]⟩

theorem minor (hk : k ≤ (commMatrix f).rank) :
    ∃ (a : Fin k ↪ X) (e : Fin k ↪ Y),
      (commMatrix (fun i j => f (a i) (e j))).rank = k := by
  obtain ⟨a,ha⟩ := columns (k := k) (commMatrix f)ᵀ (by rw [rank_transpose];exact hk)
  rw [← transpose_submatrix,rank_transpose] at ha
  obtain ⟨e,he⟩ := columns ((commMatrix f).submatrix a id) ha.ge
  exact ⟨a,e,he⟩

theorem big (hn : 0 < n) (hr : 2^n ≤ (commMatrix f).rank) : ¬ Avoid f n := by
  intro h
  obtain ⟨a,e,he⟩ := minor hr
  have ht := total ((computes_iff _).mpr (h a e))
  have hx := rank_twice (fun i j => f (a i) (e j))
  rw [he] at hx
  have hh : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  omega

end LogRank.Evasive
