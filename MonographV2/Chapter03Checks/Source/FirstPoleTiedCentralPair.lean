import FirstPoleTiedCentralWide
import FirstPoleTiedCentralThin
import FirstPoleTiedCentralHead

/-! Exclude the two terminal cases with an unbounded constant and a bounded displacement. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {w : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem no_a (p : Frame V R 1 w) (a : w 0=1) (hu : V (w 7)≤1) (hc : 1<V (w 8)) :
    False := by
  have ax : (center V R 1 w).w 0=1 := picture_one (by decide) (by decide) a
  have hs : (center V R 1 w).S=1 := ground_one V
  obtain ⟨h,v⟩ := reduce_all p hu hc true a
  obtain ⟨β,ℓ,t⟩ := solve (Or.inl ⟨ax,hs⟩ : Region (center V R 1 w)) h v
  exact exclude_bsc t ax hs

theorem no_d (p : Frame V 1 S w) (d : w 2=1) (hs : V S<1)
    (hu : V (w 7)≤1) (hc : 1<V (w 8)) : False := by
  have dx : (center V 1 S w).w 2=1 := picture_one (by decide) (by decide) d
  have hr : (center V 1 S w).H=1 := ground_one V
  have hy : (center V 1 S w).S=0 := ground_small V hs
  obtain ⟨h,v⟩ := reduce_all p hu hc false rfl
  obtain ⟨β,ℓ,t⟩ := solve (Or.inr ⟨dx,hr,hy⟩ : Region (center V 1 S w)) h v
  exact exclude_bsdp t dx hr hy

#print axioms no_a
#print axioms no_d
end
end MultiplicationBudget.BReflection.Balanced.Compensated
