module

public import LogRank.ErasureClean

/-! A subtable with neither half-rank strip rule is forced by high deterministic complexity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

def Each (f : X → Y → Bool) (c : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y),
    let g := fun i j => f (l i) (e j)
    c+1 < (bitMatrix g).rank → Direction g (((bitMatrix g).rank+1)/2) (2^c)

variable {g : X → Y → Bool}

theorem Each.restrict (h : Each g c) (l : I ↪ X) (e : J ↪ Y) :
    Each (fun i j => g (l i) (e j)) c :=
  fun a b => h (a.trans l) (b.trans e)

theorem Each.swap (h : Each g c) : Each (Function.swap g) c := by
  intro I J _ _ l e
  let v := fun i j => g (e i) (l j)
  change c+1 < (bitMatrix (Function.swap v)).rank →
    Direction (Function.swap v) (((bitMatrix (Function.swap v)).rank+1)/2) (2^c)
  rw [swap_rank]
  exact fun hh => (h e l hh).symm

theorem Each.strip (hc : Each g c) (S : Finset X) : Each (LogRank.strip g S) c :=
  hc.restrict (Function.Embedding.subtype _) (Function.Embedding.refl _)

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem Each.reduce (hc : Each g c) : Each (reduced g) c :=
  hc.restrict ⟨representative g,representative_injective g⟩
    ⟨representative (Function.swap g),representative_injective _⟩

theorem Each.cost (hc : Each g c) (hr : (bitMatrix g).rank ≤ r)
    (hp : (bitMatrix g).rank ≤ 2^t+1) : Computes g (t*(c+height r)+3) := by
  induction t generalizing X Y with
  | zero =>
    simp only [pow_zero,zero_mul,zero_add] at hp ⊢
    exact (computes_rank_succ g).weaken (by omega)
  | succ t ih =>
    rw [Nat.succ_mul,Nat.add_comm (t*_ ),add_assoc]
    rw [pow_succ] at hp
    by_cases hs : (bitMatrix g).rank ≤ c+1
    · have hh := height_pos r
      exact (computes_rank_succ g).weaken (by omega)
    apply (reduced_computes g).mp
    have hd : Direction (reduced g) (((bitMatrix (reduced g)).rank+1)/2) (2^c) :=
      hc ⟨representative g,representative_injective g⟩
        ⟨representative (Function.swap g),representative_injective _⟩ (show c+1 < (bitMatrix (reduced g)).rank by rw [reduced_rank];omega)
    have hq : ((bitMatrix (reduced g)).rank+1)/2 ≤ (bitMatrix g).rank := by
      rw [reduced_rank]
      omega
    have hw : ((bitMatrix (reduced g)).rank+1)/2 ≤ 2^t+1 := by
      rw [reduced_rank]
      omega
    have ha : 2^c*(r+1) ≤ 2^(c+height r) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (lt_two_height _)
    have hb : 2^(bitMatrix g).rank < 2^(r+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rcases hd with h|h
    · exact h.compute (Nat.two_pow_pos _) ((row_card g).trans_lt hb) ha _
        (fun S hS => ih (Each.strip (Each.reduce hc) S) (le_trans hS (hq.trans hr)) (le_trans hS hw))
    exact (h.compute (Nat.two_pow_pos _) ((column_card g).trans_lt hb) ha _
      (fun S hS => ih (Each.strip (Each.swap (Each.reduce hc)) S) (le_trans hS (hq.trans hr)) (le_trans hS hw))).swap

end LogRank.Erasure
