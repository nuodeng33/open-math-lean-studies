module

public import LogRank.ChoiceReverseOnset

/-! A single restriction is chosen for the entire family of tree depths
and leaf widths. Only eight extra bits of mixing enter the selector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

/-- Log loss certified by the original communication depth. -/
def gain (r c : ℕ) : ℕ := (c-4)/(height r+1) - (height r+12)

theorem gain_iff {c : ℕ} (hb : 1 ≤ b) :
    b ≤ gain r c ↔ (height r+1)*(b+12+height r)+3 < c := by
  have he : b ≤ gain r c ↔ (b+12+height r) ≤ (c-4)/(height r+1) := by
    unfold gain
    omega
  rw [he,Nat.le_div_iff_mul_le (by omega : 0 < height r+1),mul_comm]
  have hp : 0 < (height r+1)*(b+12+height r) := by positivity
  omega

theorem gain_price (r c : ℕ) :
    c ≤ (height r+1)*(gain r c+13+height r)+3 := by
  by_contra! h
  have hh : gain r c + 1 ≤ gain r c := (gain_iff (Nat.succ_pos _)).2 (by
    rw [add_assoc (gain r c) 1 12]
    exact h)
  omega

theorem gain_of_cost {c : ℕ} (hd : cost r b < c) : 2*b+126 ≤ gain r c := by
  apply (gain_iff (by omega)).2
  rw [show 2*b+126+12 = 2*(b+64)+10 by omega]
  exact hd

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem fixed_gain (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ detCommComplexity g ≤ detCommComplexity f ∧
      ∀ b ≤ gain r (detCommComplexity f), 1 ≤ b → Mixed g (b+8) := by
  let q := gain r (detCommComplexity f)
  by_cases hq : 1 ≤ q
  · have hd : (height r+1)*(q+8+4+height r)+3 < detCommComplexity f := by
      rw [add_assoc q 8 4]
      exact (gain_iff hq).1 le_rfl
    obtain ⟨I,J,_,_,_,_,l,e,hm⟩ := restriction hr hd
    exact ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,
      (rank_pullInputs f l e).trans hr, ((computes_min f).pullInputs l e).cost_le,
      fun _ hb _ => smaller hm (Nat.add_le_add_right hb _)⟩
  exact ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,
    Function.Embedding.refl _,Function.Embedding.refl _,hr,le_rfl,
    fun _ hb ht => False.elim (hq (ht.trans hb))⟩

theorem tower_for_gain (hs : 64 ≤ s) (hk : k ≤ 2^(s-32))
    (hm : 1 ≤ b → Mixed f (b+8)) :
    Resists (tower f s (rounds b)) k b := by
  cases b with
  | zero => exact (leaf_resists hs hk).mono (by decide : 0 ≤ 4)
  | succ b => exact tower_loss hs (Nat.succ_pos _) (hm (Nat.succ_pos _)) hk

end LogRank.ChoiceTree
