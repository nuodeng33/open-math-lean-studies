module

public import LogRank.ProbeProtocol

/-! No finite list of tests for this selector makes both ranks
small, even for a two-clique graph with a short protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}
variable {H : K → Finset (J ⊕ Point n q)}

theorem dichotomy [NeZero n] {c : Point n (2*n) ↪ (J → Bool)}
    {H : K → Finset (J ⊕ Point n (2*n))}
    (hd : Describes graph (addr graph) (gates (read c) (word c)) H) :
    2^n ≤ (bitMatrix (failures (gates (read c) (word c)) H)).rank ∨
      2^(n+1) ≤ (bitMatrix (matchesAt (addr graph) H)).rank := by
  by_cases hs : 2^(n+1) ≤ (bitMatrix (matchesAt (addr graph) H)).rank
  · exact Or.inr hs
  have hh := tradeoff hd (lt_of_not_ge hs)
  rw [mul_pow] at hh
  exact Or.inl (Nat.le_of_mul_le_mul_right hh (pow_pos (NeZero.pos n) n))

abbrev Family (n : ℕ) := Point n (2*n)

def controls (n : ℕ) := height (Fintype.card (Family n))

theorem available (n : ℕ) : Nonempty (Family n ↪ (Fin (controls n) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact (lt_two_height _).le

theorem barrier (n : ℕ) [NeZero n] :
    let G := graph (n := n) (q := 2*n)
    (∀ x, G x x = true) ∧ (∀ x y, G x y = G y x) ∧
    Clusters G 2 ∧ (bitMatrix G).rank ≤ 8*n^2+3 ∧ Computes G (bits n (2*n)) ∧
      ∃ c : Family n ↪ (Fin (controls n) → Bool),
        Changes G (addr G) (gates (read c) (word c)) ∧
        (bitMatrix (full (read c) (addr G))).rank ≤ 8*n^2+4 ∧
        ∀ (K : Type) [Fintype K] (H : K → Finset (Fin (controls n) ⊕ Family n)),
          Describes G (addr G) (gates (read c) (word c)) H →
          2^n ≤ (bitMatrix (failures (gates (read c) (word c)) H)).rank ∨
          2^(n+1) ≤ (bitMatrix (matchesAt (addr G) H)).rank := by
  obtain ⟨c⟩ := available n
  have hr : (bitMatrix (graph (n := n) (q := 2*n))).rank ≤ 8*n^2+3 :=
    (rank_graph _ _).trans (by apply le_of_eq;ring)
  exact ⟨loops,symmetric,two _ _,hr,short _ _,c,describes _ loops,
    (upper _ _).trans (Nat.add_le_add_right hr 1),fun _ _ _ => dichotomy⟩

end LogRank.Contexts.Probes
