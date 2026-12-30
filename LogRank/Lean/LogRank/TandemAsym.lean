module

public import LogRank.TandemResult

/-! Extra column samples allow the column loss to be independent of the row step cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y S : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {m h q : ℕ}

private theorem balanced (m h q : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ price m h q k ≤ 4*m*(1+h+q)*m ∧
      price m h q k ≤ 4*m*(1+q)*k := by
  let t := 1+h/(q+1)
  have hdiv : q*t ≤ q+h ∧ 1+h ≤ (q+1)*t := by
    have he := Nat.div_add_mod h (q+1)
    have ht := Nat.mod_lt h (by omega : 0 < q+1)
    unfold t
    rw [mul_add q 1, mul_one, mul_add (q+1) 1, mul_one]
    rw [Nat.add_mul,one_mul] at he
    rw [Nat.add_mul q 1,one_mul]
    generalize h/(q+1) = u at *
    generalize h%(q+1) = v at *
    omega
  let k := m*t
  have hk : 1 ≤ k := Nat.mul_pos hm (Nat.le_add_right 1 _)
  have ha : q*k ≤ m*(q+h) := by
    unfold k
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left m hdiv.1
  have hb : m*(1+h) ≤ (q+1)*k := by
    unfold k
    rw [mul_left_comm (q+1)]
    exact Nat.mul_le_mul_left m hdiv.2
  have he : price m h q k = (2*(q*k)+1+2*(m*(1+h)))*m := by
    unfold price charge
    ring
  refine ⟨k,hk,?_,?_⟩
  · rw [he]
    apply Nat.mul_le_mul_right
    nlinarith only [ha,hm,Nat.zero_le (m*q)]
  · rw [he, mul_right_comm (4*m) (1+q),mul_assoc 4 m k,
      mul_comm m k,← mul_assoc 4 k m,mul_right_comm]
    apply Nat.mul_le_mul_right
    nlinarith only [hb,hk]

theorem choose_asym (P : X → Finset Y) (s₀ : S) (step : S → X → S)
    (live : ℕ → S → Finset X) (Inv : ℕ → S → Finset Y → Prop)
    (hm : 1 ≤ m) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (h0 : live 0 s₀ = univ)
    (hstep : ∀ j < m, ∀ s T, T ⊆ live j s → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live (j+1) (step s x)).card)
    (hi : Inv 0 s₀ univ)
    (hn : ∀ j < m, ∀ s U x, Inv j s U → x ∈ live j s →
      Inv (j+1) (step s x) (U ∩ P x)) :
    ∃ s U, Inv m s U ∧ Fintype.card X ≤ 2^(4*m*(1+h+q)) * (live m s).card ∧
      Fintype.card Y ≤ 2^(4*m*(1+q)) * U.card := by
  obtain ⟨k,hk,ha,hb⟩ := balanced m h q hm
  exact choose_pair P s₀ step live Inv hm hp h0 hstep hi hn hk ha hb

end LogRank.Tandem
