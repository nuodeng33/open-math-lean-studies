module

public import LogRank.SlotDualAddress

/-! A pointwise half-unit change of any signed entry cannot eliminate the full-table lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

open SlotMove SlotMix SlotMenu SlotLetters

abbrev alphabet (n : ℕ) := Letter (4*n)
abbrev localWord (n : ℕ) := Words (slots n) (alphabet n)

theorem all_responses (hn : 16 ≤ n) (hk : k ≤ letters n)
    [Fintype I] [Fintype J]
    {P : Matrix (Domain n) I ℝ} {Q : Matrix (Domain n) J ℝ}
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k) :
    ∃ p q : Fin (slots n), ∀ F : localWord n → localWord n → ℝ,
      ∀ t ε : ℝ, 0 ≤ t → Lift F (side P p) (side Q q) t → 0 ≤ ε →
      (∀ x y, |query (Paths.signed (H (4*n))) p q x y - F x y| ≤ ε) →
        2*(letters n:ℝ)*(3/4-ε) ≤ t := by
  have hf := force (family_a (4*n)) (family_b (4*n)) (SlotLetters.signal (4*n))
    hp hq hr hr' (slots_pos n) (by positivity) (log_ok hn) (scale_le hn) (enough hn hk)
  rw [amplitude] at hf
  exact hf

theorem all_table (hn : 16 ≤ n) (hk : k ≤ letters n)
    (z : Policy (Domain n) (Domain n) k)
    (ht : 0 ≤ t) {F : Domain n → Domain n → ℝ} (hz : F ∈ attainable t z)
    (he : 0 ≤ ε) (hd : ∀ x y, |Paths.signed (SlotMix.exampleTable n) x y - F x y| ≤ ε) :
    2*(letters n:ℝ)*(3/4-ε) ≤ t := by
  obtain ⟨p,q,h⟩ := all_responses hn hk z.unitP z.unitQ z.boundP z.boundQ
  have hl : Lift F z.P z.Q t := hz
  exact h (fun x y => F (p,x) (q,y)) t ε ht
    (ProductRate.pull hl (fun x => (p,x)) (fun y => (q,y))) he
    (fun x y => hd (p,x) (q,y))

theorem withstand (hr : limit 16 ≤ r) :
    ∃ (X : Type) (_ : Fintype X) (f : X → X → Bool),
      (commMatrix f).rank ≤ r ∧
      detCommComplexity f ≤ 6*height (commMatrix f).rank ∧
      ∀ k : ℕ, 2^78*k^4 ≤ (r+1)*height (r+1)^2 →
      ∀ (z : Policy X X k) (F : X → X → ℝ), F ∈ attainable k z →
        ∃ x y, 1/2 < |Paths.signed f x y - F x y| := by
  obtain ⟨n,hn,h₁,h₂⟩ := interval hr
  refine ⟨Domain n,inferInstance,SlotMix.exampleTable n,(rank_limit n).trans h₁,SlotMix.protocol hn,?_⟩
  intro k hk z F hz
  have he : 4*k ≤ letters n := by
    have hv : 2^70 * (4*k)^4 ≤ 2^70 * letters n^4 :=
      (show 2^70 * (4*k)^4 = 2^78 * k^4 by ring).trans_le (hk.trans (at_cap hn h₂))
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left hv (by positivity))
  by_contra! hf
  have hu := all_table hn (by omega : k ≤ letters n) z (Nat.cast_nonneg _) hz
    (by norm_num : (0:ℝ) ≤ 1/2) hf
  have hv : (0:ℝ) < letters n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le n) (large n))
  linarith only [hu,hv,show 4*(k:ℝ) ≤ letters n from by exact_mod_cast he]

end LogRank.SlotDual
