module

public import LogRank.RigidCommon

/-! An unrestricted alternative for every threshold, obtained before choosing the product degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Layers Layers.Split
variable {X Y Z : Type} {r k d n m s L : ℕ} {f : X → Y → Bool}

open Halo
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem inc_degree (f : X → Y → Bool) :
    inc f 1 + (Paths.signed f).rank = finrank ℝ (degree f 2) := by
  obtain ⟨F,_,hs,hm,hi⟩ := staircase_inc f
  rw [hi,hm,mass_succ 1,hs,Nat.add_comm]

theorem side_sum (f : X → Y → Bool) :
    inc f 1 + inc (Function.swap f) 1 ≤ ((Paths.signed f).rank-1).choose 2 := by
  let s := (Paths.signed f).rank
  have hs : 1 ≤ s := (degree_pos f 1).trans_eq (first_layer f)
  have hb := quadratic_sum f
  rw [← inc_degree, ← inc_degree, show (Paths.signed (Function.swap f)).rank = s
    from rank_transpose (Paths.signed f)] at hb
  change (inc f 1+s)+(inc (Function.swap f) 1+s) ≤ (s+1).choose 2+1 at hb
  rw [Nat.choose_succ_succ s 1, Nat.choose_one_right,show Nat.succ 1 = 2 from rfl] at hb
  have hi : s.choose 2 = (s-1).choose 2 + (s-1) := by
    simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hs,Nat.choose_one_right,Nat.add_comm] using
      Nat.choose_succ_succ (s-1) 1
  change _ ≤ (s-1).choose 2
  omega

theorem deficient (f : X → Y → Bool) :
    deficiency f = ((Paths.signed f).rank-1).choose 2 - inc f 1 := by
  have hs : 1 ≤ (Paths.signed f).rank := (degree_pos f 1).trans_eq (first_layer f)
  have he := Nat.choose_succ_succ ((Paths.signed f).rank-1) 1
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hs,Nat.choose_one_right,
    show Nat.succ 1 = 2 from rfl] at he
  unfold deficiency
  rw [← inc_degree]
  omega

theorem either_side (f : X → Y → Bool)
    (h : ((Paths.signed f).rank-1).choose 2 ≤ L.choose 2 + n.choose 2 + 1) :
    full_price f L ∨ full_price (Function.swap f) n := by
  have he := side_sum f
  by_cases hc : inc f 1 ≤ L.choose 2
  · exact Or.inl (full_of_inc f hc)
  exact Or.inr (full_of_inc _ (by omega))

theorem dichotomy (f : X → Y → Bool) (L : ℕ) :
    full_price f L ∨
    Computes f (Nat.clog 2 (Paths.signed f).rank +
      Nat.sqrt (2 * (((Paths.signed f).rank-1).choose 2 - (L.choose 2 + 1))) + 2) := by
  by_cases h : inc f 1 ≤ L.choose 2
  · exact Or.inl (full_of_inc f h)
  obtain ⟨P,he,hd⟩ := clique_protocol f
  refine Or.inr ⟨P,he,hd.trans ?_⟩
  rw [deficient]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by omega) _))) _) _

end LogRank.Rigid
