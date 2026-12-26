module

public import RankCompetition.NR01.TransferDiagonalSupport
public import RankCompetition.NR01.TransferOddRigidity

/-! Across all terms, there are at most r(n−2) positive
positions supplied by a single label. For odd orders each
one-label graph also contains no rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Diagonals

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

def singles (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) :=
  univ.filter fun p : Fin n × Fin n =>
    (univ.filter fun k => 0 < u p.1 k * v k p.2).card = 1

lemma covered (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) :
    singles u v ⊆ univ.biUnion (fun k => tight (fun i => u i k) (v k)) := by
  intro p hp
  obtain ⟨k,hk⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have ht (l) : 0 < u p.1 l * v l p.2 ↔ l = k := by
    have h := congrArg (fun s : Finset (Fin r) => l ∈ s) hk
    simpa using h
  have hh : slack n p.1 p.2 = u p.1 k * v k p.2 := by
    rw [he]
    exact sum_eq_single_of_mem k (mem_univ _) fun l _ hne =>
      le_antisymm (le_of_not_gt (fun h => hne ((ht l).mp h))) (mul_nonneg (hu _ _) (hv _ _))
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,((ht k).mpr rfl).trans_eq hh.symm,hh.symm⟩⟩

theorem singles_bound (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) :
    (singles u v).card ≤ r * (n-2) := by
  have hs (k i j) : u i k * v k j ≤ slack n i j := by
    rw [he]
    exact single_le_sum (s := univ) (f := fun l => u i l*v l j)
      (fun _ _ => mul_nonneg (hu _ _) (hv _ _)) (mem_univ _)
  have ht (k) : (tight (fun i => u i k) (v k)).card ≤ n-2 :=
    Nat.le_sub_of_add_le (tight_bound hn (fun _ => hu _ k) (hv k) (hs k))
  have hc := ((card_le_card (covered hu hv he)).trans card_biUnion_le).trans
    (sum_le_sum fun k _ => ht k)
  rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hc

theorem odd_no_rectangle (ho : Odd n) (hn : 3 ≤ n) (a b : Fin n → ℝ)
    {x y z w : Fin n} (hx : x ≠ y) (hz : z ≠ w)
    (h₁ : (x,z) ∈ tight a b) (h₂ : (x,w) ∈ tight a b)
    (h₃ : (y,z) ∈ tight a b) (h₄ : (y,w) ∈ tight a b) : False := by
  obtain ⟨hp,he₁⟩ := (mem_filter.mp h₁).2
  obtain ⟨_,he₂⟩ := (mem_filter.mp h₂).2
  obtain ⟨_,he₃⟩ := (mem_filter.mp h₃).2
  obtain ⟨hq,he₄⟩ := (mem_filter.mp h₄).2
  apply OddPower.minor_ne ho hn hx hz (mul_pos hp hq).ne'
  simp only at he₁ he₂ he₃ he₄
  rw [← he₁,← he₂,← he₃,← he₄]
  ring

end RankCompetition.NR01.Transfer.Diagonals
