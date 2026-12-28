module

public import LogRank.BlockPattern
public import LogRank.BlockTape

/-! Following Pabbaraju (arXiv:2608.02533v2, §3), make different block
certificates mutually incompatible. Here all sufficiently large subsets are used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


structure Board (n : ℕ) where
  segment : Fin n → ℕ → Finset (Fin n)
  time : Finset (Fin n) → Fin n → ℕ
  width : ∀ j t, (segment j t).card ≤ 512*(t+1)
  nested : ∀ j, Monotone (segment j)
  hit : ∀ S : Finset (Fin n), n ≤ 64*S.card →
    (∑ j, time S j) < n ∧ ∀ j, (segment j (time S j) ∩ S).Nonempty

theorem board_exists (hn : 0 < n) : Nonempty (Board n) := by
  obtain ⟨P,t,hw,hm,he⟩ := tapes hn
  exact ⟨⟨P,t,hw,hm,he⟩⟩

abbrev Key (n : ℕ) := Fin n × Finset (Fin n)

def accepts (B : Board n) (u : Key n) (x y : Square n) : Prop :=
  n ≤ 64*u.2.card ∧
  (∀ b, apart (x u.1 b) (y u.1 b) ↔ b ∈ u.2) ∧
  ∀ a, a ≠ u.1 → ∀ b ∈ B.segment u.1 (B.time u.2 a), ¬ apart (x a b) (y a b)

open scoped Classical
def relation (B : Board n) (x y : Square n) : Bool := decide (∃ u, accepts B u x y)

theorem relation_iff (B : Board n) (x y : Square n) :
    relation B x y = true ↔ ∃ u, accepts B u x y :=
  decide_eq_true_iff

theorem rich_relation (B : Board n) : Rich (relation B) := by
  intro i S hS x y hg
  refine (relation_iff B x y).mpr ⟨(i,S),hS,fun b => ?_,?_⟩
  · exact (hg i b).trans (and_iff_right rfl)
  intro a ha b _ h
  exact ha ((hg a b).mp h).1

theorem relation_diag (B : Board n) (hn : 0 < n) (x : Square n) : relation B x x = false := by
  by_contra! h
  obtain ⟨u,h₁,h₂,_⟩ := (relation_iff B x x).mp (Bool.eq_true_of_not_eq_false h)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < u.2.card by omega)
  exact ((h₂ j).mpr hj).1 rfl

variable {B : Board n} {u v : Key n} {x y : Square n}

theorem first_hit (hu : accepts B u x y) (hv : accepts B v x y)
    (ht : B.time u.2 v.1 ≤ B.time v.2 u.1) : u.1 = v.1 := by
  by_contra hd
  obtain ⟨b,hb⟩ := (B.hit _ hu.1).2 v.1
  obtain ⟨hs,hm⟩ := mem_inter.mp hb
  exact hv.2.2 u.1 hd b (B.nested v.1 ht hs) ((hu.2.1 b).mpr hm)

theorem accepts_unique (hu : accepts B u x y) (hv : accepts B v x y) : u = v := by
  have he : u.1 = v.1 :=
    (le_total (B.time u.2 v.1) (B.time v.2 u.1)).elim
      (first_hit hu hv) (fun h => (first_hit hv hu h).symm)
  refine Prod.ext he (Finset.ext fun b => ?_)
  rw [← hu.2.1 b,← hv.2.1 b,he]

end LogRank.BlockLift
