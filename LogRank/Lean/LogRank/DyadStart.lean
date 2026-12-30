module

public import LogRank.DyadTuple

/-! A fixed target for the whole sum bounds every subset entropy,
not just the entropy of a particular coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G] {m : ℕ} {p : Fin m → Law G} {a : G}

def hit (m : ℕ) (a : G) : Finset (Fin m → G) :=
  univ.filter fun z => ∑ i, z i = a

theorem hit_weight (p : Fin m → Law G) (a : G) :
    weight (draws p) (hit m a) =
      ∑ z : Fin m → G, if ∑ i, z i = a then ∏ i, (p i).val (z i) else 0 := by
  simp only [weight,hit,mem_filter,mem_univ,true_and,draws]

theorem hit_subset (hp : 0 < weight (draws p) (hit m a)) (c : Mask m) :
    info (within (draws p) (hit m a)) (selectSum c) ≤ -log (weight (draws p) (hit m a)) := by
  let Y := fun z : Fin m → G => a - otherSum c z
  apply coin_entropy (draws p) (selectSum c) Y _ hp
  · apply splice_independent _ _ _ (switch G c) (switch_prob p c)
    · intro z
      apply sum_congr rfl
      intro i _
      by_cases h : c i = 0 <;> simp [switch,splice,h]
    · intro z
      unfold Y otherSum
      apply congrArg (a - ·)
      apply sum_congr rfl
      intro i _
      by_cases h : c i = 0 <;> simp [switch,splice,h]
  intro z
  simp only [hit,mem_filter,mem_univ,true_and,Y,eq_sub_iff_add_eq,split_sum]

theorem start (hp : 0 < weight (draws p) (hit m a)) :
    average (within (draws p) (hit m a)) selectSum ≤
      -log (weight (draws p) (hit m a)) := by
  rw [average]
  exact (E_le (g := fun _ => -log (weight (draws p) (hit m a)))
    (fun c _ => hit_subset hp c)).trans_eq (E_const _ _)

end LogRank.Dyad
