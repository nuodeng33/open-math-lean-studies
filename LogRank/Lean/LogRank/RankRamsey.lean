module

public import LogRank.GridCriterion

/-! The graph convention here is the adjacency matrix plus the
identity. A clique means a principal all-one square, including its
diagonal. Compare Beniamini, Linial and Shraibman, arXiv:2405.07337. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

def Clique {U : Type} (g : U → U → Bool) (m : ℕ) : Prop :=
  ∃ l : Fin m ↪ U, ∀ i j, g (l i) (l j) = true

theorem diagonal_list (f : Fin (2^(n+1)) → Fin (2^(n+1)) → Bool) :
    ∃ (b : Bool) (l : Fin (2^n) ↪ Fin (2^(n+1))), ∀ i, f (l i) (l i) = b := by
  let S (b : Bool) := univ.filter fun i => f i i = b
  have hc : (S false).card + (S true).card = 2^(n+1) := by
    have he (i : Fin (2^(n+1))) :
        (if f i i = false then 1 else 0) + (if f i i = true then 1 else 0) = 1 := by
      cases f i i <;> decide
    simp only [S,card_filter,← sum_add_distrib,he,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
  have hs : ∃ b, 2^n ≤ (S b).card := by
    have hu := hc.trans (pow_succ 2 n)
    by_cases hh : 2^n ≤ (S false).card
    · exact ⟨_,hh⟩
    exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hs
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^n)) ≤ Fintype.card ↥(S b) by simpa using hb)
  exact ⟨b,u.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i =>
    (mem_filter.mp (u i).property).2⟩

def GraphAt (R n : ℕ) : Prop :=
  ∀ g : Fin (2^n) → Fin (2^n) → Bool,
    Function.swap g = g → (∀ i, g i i = true) → (bitMatrix g).rank ≤ (R+1)^2 →
      Clique g (side (2*R) (n+1))

theorem GraphAt.atSize (h : GraphAt R n) : AtSize R (n+1) := by
  intro f hf
  obtain ⟨b,l,hl⟩ := diagonal_list f
  let U := Fin (2^(n+1))
  let u (i j : U) := decide (f i j = b)
  let a (i) := (l i,l i)
  let g (i j) := Dilute.mirror u (a i) (a j)
  have he (i j) : g i j = (u (l i) (l j) && u (l j) (l i)) := rfl
  have hs : Function.swap g = g := by
    funext i j
    rw [Function.swap,he,he,Bool.and_comm]
  have hd i : g i i = true := by simp [he,u,hl]
  have hr : (bitMatrix g).rank ≤ (R+1)^2 := by
    apply (rank_pullInputs (Dilute.mirror u) a a).trans
    rw [Dilute.rank_mirror]
    apply Nat.pow_le_pow_left
    have hu : bitMatrix u = colorMatrix f b := by ext; simp [u]
    rw [hu]
    exact (color_rank_le f b).trans (Nat.add_le_add_right hf 1)
  obtain ⟨j,hj⟩ := h g hs hd hr
  refine ⟨b,j.trans l,j.trans l,fun x y => ?_⟩
  have hm := hj x y
  rw [he,Bool.and_eq_true] at hm
  exact of_decide_eq_true hm.1

end LogRank.Grid
