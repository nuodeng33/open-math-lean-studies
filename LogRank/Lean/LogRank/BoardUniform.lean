module

public import LogRank.BoardGap

/-! The same table resists every extension and every family of maps with a common law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


open BlockLift
variable {m p : ℕ} [Fintype X] {f : X → X → Bool}

def Rigid (m p a b : ℕ) (F : X → Y → Bool) [Fintype Y] : Prop :=
  ∀ {A B I : Type} [Fintype A] [Fintype B] [Fintype I] (M : A → B → Bool)
    (l : X → A) (e : Y → B) (T : I → B → B), Common T →
    (∀ u v, M (l u) (e v) = F u v) →
    (commMatrix M).rank ≤ (commMatrix F).rank + a →
    ∃ E : Finset I, 2^b * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, Costly m p (Translates.change (T i) M)

theorem rigid (hf : StableFamily m p f) (x₀ : X) (hs : labelBits s a ≤ p)
    (hz : 2^b * Fintype.card X ≤ 2^s) :
    Rigid m p a b (board s f) := by
  intro A B I _ _ _ M l e T ht he hr
  let g := fun u => M (l u)
  refine ⟨badSet x₀ g T e,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x₀⟩))
    rw [← mul_assoc,mul_comm (Fintype.card X)]
    exact (Nat.mul_le_mul_right _ hz).trans (exceptional x₀ g ht e)
  intro i hi
  have hu : ∀ y, usable x₀ g e (T i) y :=
    of_not_not fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  exact costly hf he x₀ hu hr hs

theorem depth_upper [Fintype Y] {f : X → Y → Bool} (s : ℕ) :
    detCommComplexity (board s f) ≤
      height s + (2+detCommComplexity f) := by
  cases isEmpty_or_nonempty (Fin s) with
  | inl h =>
    apply Computes.cost_le
    exact ⟨.leaf false,funext fun x => isEmptyElim x.1,Nat.zero_le _⟩
  | inr h =>
    obtain ⟨P,hp,hd⟩ := computes_min f
    have h₁ : Fintype.card (Fin 4) ≤ 2^2 := by decide
    have h₂ : Fintype.card (Fin s) ≤ 2^height s := by
      rw [Fintype.card_fin]
      exact (lt_two_height s).le
    choose Q' hd' he' using fun i : Fin 4 =>
      pull_protocol P (fun u : Row s X => u.2 i) (Prod.snd : Col s Y → Y)
    have ht (j : Fin s) := sendRight h₁ (fun v : Col s Y => v.1 j)
      Q' (d := detCommComplexity f) (fun i => (hd' i).trans_le hd)
    choose Q hq he using ht
    obtain ⟨R,hr,hg⟩ := sendLeft h₂ Prod.fst Q hq
    apply Computes.cost_le
    refine ⟨R,?_,hr⟩
    funext u v
    rw [hg,he,he',hp]
    rfl

end LogRank.Switchboard
