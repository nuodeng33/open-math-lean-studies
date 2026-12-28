module

public import WitnessRows.Quads

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

def witnesses (A D : Finset ℤ) (R : ℕ) := (quads A D).filter fun w =>
  w.2.1 ≠ w.2.2 ∧ (row A D (total w)).card ≤ R ∧ (row A (-D) (crossed w)).card ≤ R

lemma direct_bound (h : sparse A M) (small : 2*D.card*M ≤ R^2) :
    ((quads A D).filter fun w => total w ∈ heavy A D R).card ≤ 2*D.card^2 := by
  rw [←sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun x _ => total_count A D x)).trans (heavy_energy h small)

lemma reflected_bound (h : sparse A M) (small : 2*D.card*M ≤ R^2) :
    ((quads A D).filter fun w => crossed w ∈ heavy A (-D) R).card ≤ 2*D.card^2 := by
  rw [←sum_card_fiberwise_eq_card_filter]
  have bound := heavy_energy (D := -D) (R := R) h (by rwa [card_neg])
  rw [card_neg] at bound
  exact (sum_le_sum (fun x _ => crossed_count A D x)).trans bound

lemma partition_bound (h : sparse A M) (small : 2*D.card*M ≤ R^2) :
    addEnergy A D ≤ (witnesses A D R).card+A.card*D.card+4*D.card^2 := by
  let X := (quads A D).filter fun w => total w ∈ heavy A D R
  let Y := (quads A D).filter fun w => crossed w ∈ heavy A (-D) R
  let Z := (quads A D).filter fun w => w.2.1 = w.2.2
  have sub : quads A D ⊆ witnesses A D R ∪ Z ∪ (X ∪ Y) := by
    intro w hw
    by_cases diag : w.2.1 = w.2.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,diag⟩))
    rcases le_or_gt (row A D (total w)).card R with l|l
    · rcases le_or_gt (row A (-D) (crossed w)).card R with r|r
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,diag,l,r⟩))
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨hw,mem_filter.mpr ⟨crossed_mem hw,r⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
      ⟨hw,mem_filter.mpr ⟨total_mem hw,l⟩⟩))
  have count := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have px : X.card ≤ 2*D.card^2 := direct_bound h small
  have py : Y.card ≤ 2*D.card^2 := reflected_bound h small
  have pz : Z.card ≤ A.card*D.card := same_count A D
  change (quads A D).card ≤ _
  omega

theorem many (ha : A.card = N) (hd : D.card = N) (h : sparse A M)
    (small : 2*N*M ≤ R^2) (bad : 17*(A+D).card < N^2) :
    12*N^2 < (witnesses A D R).card := by
  have le := le_card_add_mul_addEnergy A D
  have cap := partition_bound (D := D) (R := R) h (by rwa [hd])
  rw [ha,hd] at le cap
  by_contra! few
  have high : addEnergy A D ≤ 17*N^2 := by linarith only [cap,few]
  have pos : 0 < N^2 := Nat.zero_lt_of_lt bad
  linarith only [le,Nat.mul_lt_mul_of_pos_right bad pos,Nat.mul_le_mul_left (A+D).card high]

end
end MultiplicationBudget.WitnessRows
