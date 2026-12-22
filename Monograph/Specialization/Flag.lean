module

public import Specialization.Leading

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule

variable {K ι : Type} [Field K] [CharZero K] [LinearOrder ι] [Fintype ι]
  {O : ValuationSubring K} {x : ι → K} {S : Directions K} {d : Diff K}

def Permitted (O : ValuationSubring K) (S : Directions K) (x : ι → K) (i : ι) :=
  ∃ B, Extension (baseRing O S) (nullIdeal O S) B ∧ Leading B x i

open Classical in
def choices (O : ValuationSubring K) (S : Directions K) (x : ι → K) : Finset ι :=
  Finset.univ.filter (Permitted O S x)

lemma choices_iff {i : ι} : i ∈ choices O S x ↔ Permitted O S x i := by simp [choices]

/-- The available leading positions detect all tangent directions. In
particular, omitting them cannot conceal an extra scalar parameter. -/
theorem detect (hd : d ∈ S) (seen : ∀ i ∈ choices O S x, d (x i) = 0) :
    ∀ i, d (x i) = 0 := by
  classical
  let R := baseRing O S
  let H := span R (x '' (choices O S x : Set ι))
  let M := span R (Set.range x)
  have fix : ∀ a ∈ R, d a = 0 := fun _ h => h.2 d hd
  have kill : ∀ a ∈ H, d a = 0 := by
    apply holds fix
    rintro _ ⟨i,hi,rfl⟩
    exact seen _ hi
  have base : H ≤ M := span_mono (Set.image_subset_range ..)
  by_cases reduced : ∃ n : ℕ, M^(n+1) ≤ H*M^n
  · exact fun i => forced fix kill (fg_span (Set.finite_range x)) reduced
      (subset_span (Set.mem_range_self i))
  obtain ⟨B,j,ext,nz,int,van⟩ := projective x rfl base (local_base O S) reduced
  obtain ⟨k,large,first⟩ := leading_in_chart (O := B) nz
    (fun i => int _ (subset_span (Set.mem_range_self i)))
  have ok : k ∈ choices O S x := choices_iff.mpr ⟨B,ext,first⟩
  exact (large (van _ (subset_span (Set.mem_image_of_mem x ok)))).elim

end
end MultiplicationBudget.Specialization
