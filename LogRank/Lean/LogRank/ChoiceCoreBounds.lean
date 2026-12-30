module

public import LogRank.ChoiceCoreFactor
public import LogRank.ChoiceCoreProduct
public import LogRank.RelayCostProtocol

/-! Real Boolean rank and deterministic communication bounds for one
level of a three-bit selector with arbitrary payload. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y A B : Type}

/-- The selector expansion has one shared constant term per coordinate. -/
theorem rank_upper_sharp [Fintype Y] [Fintype B]
    (f : X → Y → Bool) (g : A → B → Bool) :
    (commMatrix (gate f g)).rank ≤ (2*(commMatrix f).rank+1)^3 * (commMatrix g).rank := by
  obtain ⟨I,_,bit,u,v,hI,h⟩ := bit_expansion f
  obtain ⟨e,U,_,hG⟩ := TwinMinor.basis_model g
  let J := (Fin 3 → I) × Fin (bitMatrix g).rank
  let L : Matrix (Input X A) J ℝ := Matrix.of fun x p =>
    (∏ i, u (x.1 i) (p.1 i)) * (if g (x.2 (bit ∘ p.1)) (e p.2) then 1 else 0)
  let R : Matrix J (Input Y B) ℝ := Matrix.of fun p y =>
    (∏ i, v (y.1 i) (p.1 i)) * U (y.2 (bit ∘ p.1)) p.2
  have hM : commMatrix (gate f g) = L * R := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    have hp (z : Fin 3 → I) :
        (∑ j, L x (z,j) * R (z,j) y) =
        (∏ i, u (x.1 i) (z i) * v (y.1 i) (z i)) *
          bitMatrix g (x.2 (bit ∘ z)) (y.2 (bit ∘ z)) := by
      rw [hG,Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [L,R,of_apply,prod_mul_distrib]
      ring
    simp only [hp]
    exact (word_expansion h x.1 y.1 (fun w => bitMatrix g (x.2 w) (y.2 w))).symm
  rw [hM]
  apply (rank_mul_le_left L R).trans
  apply (rank_le_card_width L).trans
  simp only [J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hI,matrix_eq,le_refl]

theorem rank_upper [Fintype Y] [Fintype B] (f : X → Y → Bool) (g : A → B → Bool) :
    (commMatrix (gate f g)).rank ≤ 8*((commMatrix f).rank+1)^3 * (commMatrix g).rank := by
  apply (rank_upper_sharp f g).trans
  apply Nat.mul_le_mul_right
  rw [show (8:ℕ) = 2^3 by decide,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem rank_lower [Fintype Y] [Fintype B] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (g : A → B → Bool) :
    (commMatrix g).rank ≤ (commMatrix (gate f g)).rank := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact rank_pullInputs (gate f g) (fun a => (fun _ => x,fun _ => a))
    (fun b => (fun _ => y,fun _ => b))

theorem computes {m n : ℕ} {f : X → Y → Bool} {g : A → B → Bool}
    (hf : Computes f m) (hg : Computes g n) : Computes (gate f g) (3*m+n) :=
  RelayCost.select (fun i (x : Input X A) (y : Input Y B) => f (x.1 i) (y.1 i))
    (fun i => hf.pullInputs (fun x : Input X A => x.1 i) (fun y : Input Y B => y.1 i))
    (fun w x y => g (x.2 w) (y.2 w))
    (fun w => hg.pullInputs (fun x : Input X A => x.2 w) (fun y : Input Y B => y.2 w))

theorem communication [Fintype X] [Fintype A] (f : X → Y → Bool) (g : A → B → Bool) :
    detCommComplexity (gate f g) ≤ 3*detCommComplexity f + detCommComplexity g :=
  (computes (computes_min f) (computes_min g)).cost_le

theorem communication_lower [Fintype X] [Fintype A] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (g : A → B → Bool) :
    detCommComplexity g ≤ detCommComplexity (gate f g) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ((computes_min (gate f g)).pullInputs (fun a => (fun _ => x,fun _ => a))
    (fun b => (fun _ => y,fun _ => b))).cost_le

end LogRank.ChoiceTree
