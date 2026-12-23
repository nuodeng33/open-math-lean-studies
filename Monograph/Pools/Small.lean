module

public import Pools.Tests

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {Y : S → ℕ} {ρ w B : ℝ} {r : ℕ}

abbrev Quarters (J : Type) := (J × Bool) × Bool

lemma component (z : Quarters Unit → ℕ) (j : Quarters Unit) :
    z j ≤ pairs (pairs z) () := by
  rcases j with ⟨⟨⟨⟩,s⟩,t⟩
  change z (((),s),t) ≤ _
  unfold pairs together
  simp only [id_eq]
  cases s <;> cases t <;> omega

def small (r : ℕ) (v : Unit → ℕ) := bit (v () ≤ r)

theorem small_test (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ)
    (scale : ((r:ℝ)+1)*ρ ≤ B) (cost : 1 ≤ B*w^4) (ww : 1 ≤ w) :
    Resilient Y (fun z : Quarters Unit → ℕ => small r (pairs (pairs z))) B w := by
  have bp : 0 ≤ B := le_trans (by positivity) scale
  refine ⟨bp,fun _ => bit_nonneg _,?_⟩
  intro F g
  by_cases all : F = univ
  · have count : F.card = 4 := by
      rw [all,card_univ]
      simp [Quarters,Fintype.card_prod]
    rw [count]
    exact (avg_le (fun _ => bit_le _)).trans cost
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall all)
  apply le_trans _ (le_mul_of_one_le_right bp (one_le_pow₀ ww))
  apply le_trans _ scale
  have cmp (x : Quarters Unit → S) :
      small r (pairs (pairs (masked Y F g x))) ≤
        if Y (x i) ∈ range (r+1) then (1:ℝ) else 0 := by
    split
    · exact bit_le _
    next no =>
      apply le_of_eq
      apply bit_no
      intro low
      have bound := (component _ i).trans low
      rw [masked,ite_eq_right hi] at bound
      exact no (mem_range.mpr (Nat.lt_succ_of_le bound))
  apply (avg_mono cmp).trans
  rw [coordinate_mean (T := fun _ => S) i (fun s => if Y s ∈ range (r+1) then (1:ℝ) else 0)]
  simpa only [Nat.cast_add,Nat.cast_one] using hits cap pos (range (r+1)) (card_range _).le

end
end MultiplicationBudget.Pools
