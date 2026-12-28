import DynamicRank
import Mathlib.Analysis.Real.Cardinality
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

theorem avoid_countable {S : Set ℝ} (hs : S.Countable) : ∃ x : ℝ, 0 < x ∧ x ∉ S := by
  by_contra! h
  have hh := (hs.union (hs.image (fun x => -x))).union (Set.countable_singleton 0)
  refine Set.not_countable_univ (Set.Countable.mono ?_ hh)
  intro x _
  rcases lt_trichotomy 0 x with hp|rfl|hn
  · exact Or.inl (Or.inl (h x hp))
  · exact Or.inr rfl
  exact Or.inl (Or.inr ⟨-x,h (-x) (neg_pos.mpr hn),neg_neg x⟩)

def Short (s n : ℕ) (T : Finset ℕ) : Prop :=
  T.card < 2*s ∧ ¬ Icc 1 n ⊆ T

def exceptional (s n : ℕ) (T : Finset ℕ) : Set ℝ :=
  {η | ∀ v : Point s, (∀ k ∈ T, tangent s k v = 0) → change η n s v = 0}

theorem finite_exceptional (ht : Short s n T) : (exceptional s n T).Finite := by
  obtain ⟨k,hk,hm⟩ := not_subset.mp ht.2
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  obtain ⟨x,hx,hx'⟩ := leave_one ht.1 hm
  let P := sampled (Icc 1 n) (fun j => tangent s j x)
  have hp : P ≠ 0 := by
    intro he
    have hv : P.coeff k = 1 := by rw [show P = _ from rfl,sampled_coeff,ite_eq_left hk,hx']
    simp [he] at hv
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro η hη
  have hz := hη x hx
  change P.eval η = 0
  rw [show P = _ from rfl,sampled_eval]
  refine Eq.trans ?_ hz
  unfold change
  simp [smul_eq_mul]
  symm
  exact sum_bij (fun i _ => i+1)
    (fun i hi => mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩)
    (fun _ _ _ _ he => by omega)
    (fun b hb => by
      rw [mem_Icc] at hb
      exact ⟨b-1,mem_range.mpr (by omega),by omega⟩) (fun _ _ => mul_comm _ _)

/-- Choose the same positive number simultaneously for every order bound,
number of atoms and finite measurement set. -/
theorem all_scales :
    ∃ η : ℝ, 0 < η ∧ ∀ s n : ℕ, ∀ T : Finset ℕ, Short s n T →
      ∃ v : Point s, (∀ k ∈ T, tangent s k v = 0) ∧ change η n s v ≠ 0 := by
  have hc : (⋃ s : ℕ, ⋃ n : ℕ, ⋃ t : {T : Finset ℕ // Short s n T},
      exceptional s n t.val).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun t => (finite_exceptional t.property).countable
  obtain ⟨η,hη,ht⟩ := avoid_countable hc
  refine ⟨η,hη,?_⟩
  intro s n T hT
  by_contra! hh
  exact ht (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr
    ⟨n,Set.mem_iUnion.mpr ⟨⟨T,hT⟩,hh⟩⟩⟩)

/-- The same scale works even if the set of orders is selected after
seeing the values, with no regularity hypothesis on that selection. -/
theorem generic_scale (s n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : Finset ℕ, Short s n T →
      ∃ v : Point s, (∀ k ∈ T, tangent s k v = 0) ∧ change η n s v ≠ 0 := by
  obtain ⟨η,hη,ht⟩ := all_scales
  exact ⟨η,hη,ht s n⟩

end ScalarDecision
end
