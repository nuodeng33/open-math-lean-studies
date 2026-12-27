module

public import RankCompetition.NR01.TransferNineShortRoster

/-! Rows of the reference list contain distinct masks
in increasing order. Their lengths agree with the
three ranges of row indices. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def rises : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::s => decide (a < b) && rises (b::s)

lemma rises_strict {L : List ℕ} (h : rises L = true) : L.Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b s =>
      rw [rises,Bool.and_eq_true,decide_eq_true_eq] at h
      have hs := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,hs⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact h.1
      exact h.1.trans ((List.pairwise_cons.mp hs).1 c hc)

lemma roster_sorted {A : List ℕ} (ha : A ∈ roster) : A.Pairwise (· < ·) := by
  have h : roster.all rises = true := by decide +kernel
  exact rises_strict (List.all_eq_true.mp h _ ha)

theorem roster_unique {A : List ℕ} (ha : A ∈ roster) : A.Nodup :=
  (roster_sorted ha).imp fun h => ne_of_lt h

def maskCount (i : ℕ) := if i < 139 then 30 else if i < 226 then 28 else 26

theorem row_size (i : ℕ) (hi : i < 276) : (roster[i]?.getD []).length = maskCount i := by
  have hh : (List.range 276).all (fun j => (roster[j]?.getD []).length == maskCount j) = true :=
    by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hh _ (List.mem_range.mpr hi))

end RankCompetition.NR01.Odd.Nine
