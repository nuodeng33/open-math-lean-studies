module

public import FrequencyPacking.Majority

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {A B : Set ℝ} {a b L M : ℝ} {k j : ℕ} {U : Finset ℕ}
variable {w : ℕ → ℝ} {q : ℂ} {buckets : ℕ → Finset ℕ}

def band (M : ℝ) := Set.Icc (-(1/(4*M))) (1/(4*M))

def group (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℂ) (U : Finset ℕ) :=
  {x | ∀ k ∈ U, good w q (buckets k) x}

lemma group_closed : IsClosed (group w buckets q U) := by
  rw [show group w buckets q U = ⋂ k ∈ U, {x | good w q (buckets k) x} by
    ext;simp [group]]
  exact isClosed_iInter (fun _ => isClosed_iInter fun _ => closed_good ..)

def Aligned (M : ℝ) (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (U : Finset ℕ) :=
  ∀ k ∈ U, ∀ z ∈ buckets k, 2^k*M ≤ z ∧ (z:ℝ) < 2^(k+1)*M ∧ 0 ≤ w z

lemma gap (mp : 0 < M) (h : Aligned M w buckets U) (q : ℂ) (mem : j ∈ cover U) :
    Excludes (group w buckets q U) (1/M) (j+2) := by
  obtain ⟨k,hk,level⟩ := in_cover.mp mem
  intro x hx y hy small
  obtain ⟨z,hit,left,right⟩ := common (fun z hz => (h k hk z hz).2.2) (hx k hk) (hy k hk)
  obtain ⟨lo,hi,_⟩ := h k hk z hit
  exact cell_exclusion mp level lo hi left right small

theorem simultaneous (mp : 0 < M) (h : Aligned M w buckets U) (q : ℂ) :
    volume.real (band M ∩ group w buckets q U) ≤ (1/M) / 2^(cover U).card := by
  let J := (cover U).image (fun j => j+2)
  have eq : J.card = (cover U).card :=
    Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  rw [←eq]
  apply packing (a := -(1/(4*M))) (by positivity)
  · intro x hx
    refine ⟨hx.1.1,hx.1.2.trans ?_⟩
    field_simp
    norm_num
  intro j hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
  exact (gap mp h q hk).subset Set.inter_subset_right

end
end MultiplicationBudget.FrequencyPacking
