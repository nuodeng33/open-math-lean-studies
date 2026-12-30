module

public import LogRank.TurnsCore

/-! A set of words with loss d has at most d positions whose projections
contain at most half of the alphabet. The words may be arbitrarily correlated. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset
open scoped Classical

variable {Y U : Type} [Fintype U] {N d : ℕ}

def alphabetAt (g : U → Fin N → Y) (i : Fin N) := univ.image fun u => g u i

private theorem alphabet_volume (g : U → Fin N → Y) (hg : Function.Injective g) :
    Fintype.card U ≤ ∏ i, (alphabetAt g i).card := by
  let r (u : U) (i : Fin N) : ↥(alphabetAt g i) := ⟨g u i,mem_image_of_mem _ (mem_univ u)⟩
  have hr : Function.Injective r := fun _ _ he =>
    hg (funext fun i => congrArg Subtype.val (congrFun he i))
  simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective r hr

theorem free_position [Fintype Y] [Nonempty Y] (g : U → Fin N → Y)
    (hg : Function.Injective g)
    (hu : Fintype.card (Fin N → Y) ≤ 2^d * Fintype.card U)
    {J : Finset (Fin N)} (hj : d < J.card) :
    ∃ i ∈ J, Fintype.card Y < 2*(alphabetAt g i).card := by
  by_contra! h
  let a (i : Fin N) := if i ∈ J then 2 else (1:ℕ)
  have ha : ∏ i, a i = 2^J.card := by
    unfold a
    rw [← prod_filter,show univ.filter (fun i => i ∈ J) = J by ext; simp,prod_const]
  have hb (i : Fin N) : a i * (alphabetAt g i).card ≤ Fintype.card Y := by
    by_cases hi : i ∈ J
    · rw [show a i = 2 from ite_eq_left hi]
      exact h i hi
    rw [show a i = 1 from ite_eq_right hi,one_mul]
    exact card_le_univ _
  have hc := prod_le_prod (s := univ) (fun i _ => hb i)
  rw [prod_mul_distrib,ha,prod_const,card_univ,← Fintype.card_fun] at hc
  have hp : 0 < Fintype.card U :=
    Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hj) hp).not_ge
    ((Nat.mul_le_mul_left _ (alphabet_volume g hg)).trans (hc.trans hu))

end LogRank.Turns
