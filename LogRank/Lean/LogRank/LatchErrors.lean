module

public import LogRank.GlideCorrect
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Erase the union of the exceptional columns of a basis. This works
for arbitrarily many possible real-valued witnesses, chosen after the set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

variable [Fintype Y]

def sources (f : X → Y → Bool) (A : Finset Y) (n : ℕ) :=
  {v : Y → ℝ | v ∈ forms f 1 ∧ n*(A ∩ locus v).card ≤ Fintype.card Y}

def loss (f : X → Y → Bool) (A : Finset Y) (n : ℕ) :=
  Submodule.span ℝ (sources f A n)

theorem included (f : X → Y → Bool) (A : Finset Y) (n : ℕ) :
    loss f A n ≤ forms f 1 := Submodule.span_le.mpr (fun _ h => h.1)

theorem dimension [Fintype X] (f : X → Y → Bool) :
    finrank ℝ (forms f 1) ≤ (bitMatrix f).rank+1 := by
  rw [forms,finrank_span_range_col]
  simpa only [swap_rank,pow_one] using features_rank (Function.swap f) 1

theorem prune [Fintype X] (f : X → Y → Bool) (A : Finset Y) (n : ℕ) :
    ∃ B ⊆ A, n*A.card ≤ n*B.card + ((bitMatrix f).rank+1)*Fintype.card Y ∧
      ∀ v ∈ loss f A n, ∀ y ∈ B, v y = 0 := by
  let p : ↥(sources f A n) → Y → ℝ := Subtype.val
  obtain ⟨ι,e,_,he,hi⟩ := exists_linearIndependent' ℝ p
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  rw [show Set.range p = sources f A n from Subtype.range_val] at he
  have hι : Fintype.card ι ≤ (bitMatrix f).rank+1 := by
    rw [← finrank_span_eq_card hi,he]
    exact (Submodule.finrank_mono (included f A n)).trans (dimension f)
  let U := univ.biUnion fun i => A ∩ locus (p (e i))
  have hu : n*U.card ≤ ((bitMatrix f).rank+1)*Fintype.card Y := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum (s:=univ) fun i _ => (e i).property.2).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hι
  refine ⟨A \ U,sdiff_subset,?_,?_⟩
  · have hh := Nat.mul_le_mul_left n (card_le_card_sdiff_add_card (s:=A) (t:=U))
    rw [mul_add] at hh
    exact hh.trans (Nat.add_le_add_left hu _)
  intro v hv y hy
  have hl : loss f A n ≤ (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ).ker := by
    rw [loss,← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hn
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr
      ⟨(mem_sdiff.mp hy).1,mem_filter.mpr ⟨mem_univ _,hn⟩⟩⟩)
  exact LinearMap.mem_ker.mp (hl hv)

end LogRank.Latch
