module

public import LogRank.JointAddressFixed
public import LogRank.JointAddressMenuExtend

/-! High communication forces a robust simultaneous strategy gap and a local obstruction with exponentially larger allowed masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

/-- The same restriction works at every amplification length. The only
hypothesis on the original table is the bound on its ordinary rank. -/
theorem amplification (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      ∀ n : ℕ, 8 ≤ n → height r ≤ n →
      (commMatrix (amplify g n)).rank ≤ (8*(r+1))^(66*n) ∧
      detCommComplexity (amplify g n) ≤ 66*n * detCommComplexity f + 132*n + 1 ∧
      ∀ b : ℕ, detCommComplexity f ≤ cost r (b/n) ∨
        (Gap g n b ∧ ∀ k ≤ 2^(4*n),
          Resists (amplify g n) k b ∧ ¬ ProductRate.Patch (amplify g n) k b) := by
  obtain ⟨I,J,_,_,_,_,l,e,h⟩ := fixed hr
  let g := fun i j => f (l i) (e j)
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  have hd : detCommComplexity g ≤ detCommComplexity f := ((computes_min f).pullInputs l e).cost_le
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,?_⟩
  intro g' n hn hl
  obtain ⟨_,hr',hd'⟩ := size (by omega : 1 ≤ n) g
  refine ⟨hr'.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.succ_le_succ hg)) _),
    hd'.trans (by gcongr),?_⟩
  intro b
  by_cases hp : detCommComplexity f ≤ cost r (b/n)
  · exact Or.inl hp
  have hu := lt_of_not_ge hp
  have hm : Mixed g (2*(b/n+64)+6) := h _ hu
  have hv : b/n+64 ≤ 2^n := by
    have he : detCommComplexity f ≤ r+1 :=
      (computes_rank_succ f).cost_le.trans (Nat.succ_le_succ hr)
    exact (over r _).trans (hu.le.trans (he.trans
      ((lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) hl))))
  have hb : b < n*(b/n+64) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (by omega)
  have h₀ : 64 ≤ b/n+64 := Nat.le_add_left _ _
  refine Or.inr ⟨gap_of_avoids (of_mixed hm h₀) hn hb (fit hn hb hv le_rfl),?_⟩
  intro k hk
  have ht := amplify_resists hm h₀ hn hv hb hk
  exact ⟨ht,ht.no_patch⟩

end LogRank.JointAddress
