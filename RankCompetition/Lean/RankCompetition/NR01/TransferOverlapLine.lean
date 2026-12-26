module

public import RankCompetition.NR01.TransferDirect
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! If the two column spans intersect in at most one dimension,
either partial product has all its rows in the slack row space
extended by at most one direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

def blockSpan (p : Pair n r) (B : Finset (Fin r)) :=
  Submodule.span ℝ (Set.range fun k : B => fun i => p.U i k.val)

def overlap (p : Pair n r) (B : Finset (Fin r)) :=
  finrank ℝ (blockSpan p B ⊓ blockSpan p Bᶜ : Submodule ℝ (Fin n → ℝ))

def partialRow (p : Pair n r) (B : Finset (Fin r)) (i : Fin n) :=
  ∑ k ∈ B, p.U i k • (fun j => p.H j k)

lemma partial_add (p : Pair n r) (B : Finset (Fin r)) (i : Fin n) :
    partialRow p B i + partialRow p Bᶜ i = column i := by
  unfold partialRow
  rw [sum_add_sum_compl]
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  exact (p.prod i j).trans (Gon.symm i j)

lemma partial_in (p : Pair n r) (B : Finset (Fin r)) (φ : Module.Dual ℝ (Fin n → ℝ)) :
    (fun i => φ (partialRow p B i)) ∈ blockSpan p B := by
  have he : (fun i => φ (partialRow p B i)) =
      ∑ k ∈ B, φ (fun j => p.H j k) • (fun i => p.U i k) := by
    ext i
    rw [partialRow,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact (blockSpan p B).sum_mem fun k hk => (blockSpan p B).smul_mem _
    (Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩)

lemma partial_both (p : Pair n r) (B : Finset (Fin r))
    {φ : Module.Dual ℝ (Fin n → ℝ)} (h : φ ∈ (hull n).dualAnnihilator) :
    (fun i => φ (partialRow p B i)) ∈
      (blockSpan p B ⊓ blockSpan p Bᶜ : Submodule ℝ (Fin n → ℝ)) := by
  refine ⟨partial_in p B φ,?_⟩
  have he : (fun i => φ (partialRow p B i)) = -(fun i => φ (partialRow p Bᶜ i)) := by
    ext i
    rw [Pi.neg_apply,eq_neg_iff_add_eq_zero,← map_add,partial_add]
    exact ((hull n).mem_dualAnnihilator φ).mp h _ (column_mem i)
  rw [he]
  exact (blockSpan p Bᶜ).neg_mem (partial_in p Bᶜ φ)

lemma outside_wave (hn : 4 ≤ n) : ∃ f, f ∉ hull n := by
  by_contra! h
  have he : hull n = ⊤ := Submodule.eq_top_iff'.mpr h
  have hh : finrank ℝ (hull n) ≤ 3 := Gon.rank_bound n
  rw [he,finrank_top,finrank_pi,Fintype.card_fin] at hh
  omega

theorem one_line (p : Pair n r) {B : Finset (Fin r)} (hn : 4 ≤ n)
    (ho : overlap p B ≤ 1) :
    ∃ f, f ∉ hull n ∧ ∀ i, ∃ s : ℝ, partialRow p B i - s • f ∈ hull n := by
  by_cases hc : ∀ i, partialRow p B i ∈ hull n
  · obtain ⟨f,hf⟩ := outside_wave hn
    exact ⟨f,hf,fun i => ⟨0,by simpa using hc i⟩⟩
  push Not at hc
  obtain ⟨j,hj⟩ := hc
  let U := (blockSpan p B ⊓ blockSpan p Bᶜ : Submodule ℝ (Fin n → ℝ))
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (show finrank ℝ U ≤ 1 from ho)
  have he (φ) (hφ : φ ∈ (hull n).dualAnnihilator) :
      ∃ t : ℝ, ∀ i, t * v.val i = φ (partialRow p B i) := by
    let g : U := ⟨fun i => φ (partialRow p B i),partial_both p B hφ⟩
    obtain ⟨t,ht⟩ := hv g
    refine ⟨t,fun i => ?_⟩
    exact congrArg (fun w : U => w.val i) ht
  have hne : v.val j ≠ 0 := by
    intro e
    apply hj
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    obtain ⟨t,ht⟩ := he φ hφ
    rw [← ht j,e,mul_zero]
  refine ⟨partialRow p B j,hj,fun i => ⟨v.val i / v.val j,?_⟩⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  obtain ⟨t,ht⟩ := he φ hφ
  rw [map_sub,map_smul,smul_eq_mul,← ht i,← ht j]
  field_simp
  ring

end RankCompetition.NR01.Transfer
