module

public import ActivationPartition.Dyadic

@[expose] public section
namespace MultiplicationBudget.ActivationPartition
open Finset ActivationBudget
noncomputable section

def sourceUnion (g : ℕ) (G : ℕ → Finset ℕ) : Finset ℕ := (range g).biUnion G

/-- Integer counts in an actual source/bucket intersection, not formal mass. -/
def sourceBucket (P : Finset ℕ) (M : ℝ) (G : ℕ → Finset ℕ) (i k : ℕ) : Finset ℕ :=
  G i ∩ bucket P M (dyadicIndex M) k

lemma source_count (g : ℕ) (G : ℕ → Finset ℕ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G) :
    (sourceUnion g G).card = ∑ i ∈ range g, (G i).card := card_biUnion hdis

lemma source_bucket_union (g : ℕ) (G : ℕ → Finset ℕ) (M : ℝ) (k : ℕ) :
    (range g).biUnion (fun i => sourceBucket (sourceUnion g G) M G i k) =
      bucket (sourceUnion g G) M (dyadicIndex M) k := by
  ext z
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_inter.mp hi).2
  · intro h
    have hP : z ∈ sourceUnion g G := (mem_filter.mp (mem_filter.mp h).1).1
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hP
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hz,h⟩⟩

lemma source_bucket_disjoint (P : Finset ℕ) (M : ℝ) (g : ℕ) (G : ℕ → Finset ℕ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G) (k : ℕ) :
    (↑(range g) : Set ℕ).PairwiseDisjoint (fun i => sourceBucket P M G i k) := by
  intro i hi j hj h
  have hG := hdis hi hj h
  change Disjoint (G i) (G j) at hG
  change Disjoint (sourceBucket P M G i k) (sourceBucket P M G j k)
  exact hG.mono (fun _ hz => (mem_inter.mp hz).1) (fun _ hz => (mem_inter.mp hz).1)

theorem bucket_mass_sum (g : ℕ) (G : ℕ → Finset ℕ) (M : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G) (k : ℕ) :
    ∑ i ∈ range g, (sourceBucket (sourceUnion g G) M G i k).card =
      (bucket (sourceUnion g G) M (dyadicIndex M) k).card := by
  rw [← card_biUnion (source_bucket_disjoint (sourceUnion g G) M g G hdis k),source_bucket_union]

lemma bucket_source_disjoint (P : Finset ℕ) (M : ℝ) (G : ℕ → Finset ℕ) (i : ℕ) :
    (↑(occupied P M) : Set ℕ).PairwiseDisjoint (sourceBucket P M G i) := by
  intro k hk l hl h
  have hd := bucket_disjoint P M hk hl h
  change Disjoint (bucket P M (dyadicIndex M) k) (bucket P M (dyadicIndex M) l) at hd
  change Disjoint (sourceBucket P M G i k) (sourceBucket P M G i l)
  exact hd.mono (fun _ hz => (mem_inter.mp hz).2) (fun _ hz => (mem_inter.mp hz).2)

theorem source_mass_bound (P : Finset ℕ) (M : ℝ) (G : ℕ → Finset ℕ) (i : ℕ) :
    ∑ k ∈ occupied P M, (sourceBucket P M G i k).card ≤ (G i).card := by
  rw [← card_biUnion (bucket_source_disjoint P M G i)]
  apply card_le_card
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact (mem_inter.mp hk).1

end
end MultiplicationBudget.ActivationPartition
