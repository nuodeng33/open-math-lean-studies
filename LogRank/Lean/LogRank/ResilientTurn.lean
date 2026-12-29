module

public import LogRank.ResilientExact

/-! Descend until an actual square has a prescribed expansion and a minimum rank. The intermediate tables use original indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Sparse
variable {f : X → Y → Bool} {g : ℕ}

def Present (f : X → Y → Bool) (n g q : ℕ) :=
  ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
    let S := fun i j => f (l i) (e j)
    q ≤ (commMatrix S).rank ∧ Both S (commMatrix S).rank g

theorem Present.lift (l : I ↪ X) (e : J ↪ Y)
    (h : Present (fun i j => f (l i) (e j)) n g q) : Present f n g q := by
  obtain ⟨a,b,hh⟩ := h
  exact ⟨a.trans l,b.trans e,hh⟩

theorem Present.swap (h : Present (Function.swap f) n g q) : Present f n g q := by
  obtain ⟨a,b,hr,h₁,h₂⟩ := h
  refine ⟨b,a,?_⟩
  let S := fun i j => f (b i) (a j)
  have he : (commMatrix S).rank = (commMatrix (fun i j => Function.swap f (a i) (b j))).rank :=
    (swap_rank S).symm
  change q ≤ (commMatrix S).rank ∧ Both S (commMatrix S).rank g
  rw [he]
  exact ⟨hr,h₂,h₁⟩

def Through (n g q r d : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ¬ Present f n g q → (bitMatrix f).rank ≤ r → Computes f d

theorem missing_direction [Fintype X] [Fintype Y]
    (hg : 2 ≤ g) (hq : 2 ≤ q) (hr : (bitMatrix f).rank ≤ r)
    (hm : r ≤ 2^n) (h : q ≤ (bitMatrix f).rank) (hn : ¬ Present f n g q) :
    Direction f (retain g r) (2^fee g n) := by
  suffices Direction f (retain g (bitMatrix f).rank) (2^fee g n) from
    this.mono (retain_mono hr) le_rfl
  by_contra he
  obtain ⟨a,e,hx,hy⟩ := packed (f := f) (r := (bitMatrix f).rank) rfl
    (hq.trans h) (hr.trans hm) hg he
  exact hn ⟨a,e,h.trans hx.ge,by rw [hx];exact hy⟩

theorem no_strip (hn : ¬ Present f n g q) (S : Finset X) :
    ¬ Present (strip f S) n g q :=
  fun z => hn (Present.lift (f := f) (Function.Embedding.subtype (fun x => x ∈ S))
    (Function.Embedding.refl _) z)

theorem turn {R : ℕ} (hg : 2 ≤ g) (hq : 2 ≤ q) (hr : r ≤ R) (hm : R ≤ 2^n)
    (h : Through n g q (retain g r) d) (hd : q ≤ d) :
    Through n g q r ((fee g n+height R)+d) := by
  intro X Y _ _ F hf hl
  by_cases hh : q ≤ (bitMatrix F).rank
  case neg => exact (computes_rank_succ F).weaken (by omega)
  apply (reduced_computes F).mp
  have hn : ¬ Present (reduced F) n g q :=
    fun hp => hf (Present.lift (f := F) ⟨_,representative_injective F⟩
      ⟨_,representative_injective (Function.swap F)⟩ hp)
  have h₀ := (reduced_rank F).le.trans hl
  have hs := missing_direction hg hq h₀ (hr.trans hm) (hh.trans (reduced_rank F).ge) hn
  have hc : 2^fee g n * (R+1) ≤ 2^(fee g n+height R) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R)
  have hp : 2^(bitMatrix F).rank < 2^(R+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rcases hs with h₁|h₂
  · exact h₁.compute (Nat.two_pow_pos _) ((row_card F).trans_lt hp) hc (reduced F)
      (fun S ht => h _ _ (strip (reduced F) S) (no_strip hn S) ht)
  have hn' : ¬ Present (Function.swap (reduced F)) n g q := fun z => hn z.swap
  exact (h₂.compute (Nat.two_pow_pos _) ((column_card F).trans_lt hp) hc (Function.swap (reduced F))
    (fun S ht => h _ _ (strip (Function.swap (reduced F)) S) (no_strip hn' S) ht)).swap

end LogRank.Resilient
