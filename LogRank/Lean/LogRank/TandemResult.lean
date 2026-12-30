module

public import LogRank.TandemPrice

/-! A single state path preserves a set of columns and a large set of live rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y S : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {m h q : ℕ}

theorem choose_pair (P : X → Finset Y) (s₀ : S) (step : S → X → S)
    (live : ℕ → S → Finset X) (Inv : ℕ → S → Finset Y → Prop)
    (hm : 1 ≤ m) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (h0 : live 0 s₀ = univ)
    (hstep : ∀ j < m, ∀ s T, T ⊆ live j s → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live (j+1) (step s x)).card)
    (hi : Inv 0 s₀ univ)
    (hn : ∀ j < m, ∀ s U x, Inv j s U → x ∈ live j s →
      Inv (j+1) (step s x) (U ∩ P x))
    {a b k : ℕ} (hk : 0 < k) (ha : price m h q k ≤ a*m) (hb : price m h q k ≤ b*k) :
    ∃ s U, Inv m s U ∧ Fintype.card X ≤ 2^a * (live m s).card ∧
      Fintype.card Y ≤ 2^b * U.card := by
  obtain ⟨s,U,hI,hc⟩ := choose_price P s₀ step live Inv hm hp h0 hstep hi hn k
  exact ⟨s,U,hI,split_price Fintype.card_pos Fintype.card_pos
    (card_le_univ U) (card_le_univ (live m s)) hm hk hc ha hb⟩

theorem choose (P : X → Finset Y) (s₀ : S) (step : S → X → S)
    (live : ℕ → S → Finset X) (Inv : ℕ → S → Finset Y → Prop)
    (hm : 1 ≤ m) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (h0 : live 0 s₀ = univ)
    (hstep : ∀ j < m, ∀ s T, T ⊆ live j s → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live (j+1) (step s x)).card)
    (hi : Inv 0 s₀ univ)
    (hn : ∀ j < m, ∀ s U x, Inv j s U → x ∈ live j s →
      Inv (j+1) (step s x) (U ∩ P x)) :
    ∃ s U, Inv m s U ∧ Fintype.card X ≤ 2^(6*m*(1+h+q)) * (live m s).card ∧
      Fintype.card Y ≤ 2^(6*m*(1+h+q)) * U.card := by
  have ht : price m h q m ≤ 6*m*(1+h+q)*m := by
    unfold price charge
    have hm' : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
    nlinarith [Nat.zero_le (q*m*m), Nat.zero_le (h*m*m)]
  exact choose_pair P s₀ step live Inv hm hp h0 hstep hi hn hm ht ht

end LogRank.Tandem
