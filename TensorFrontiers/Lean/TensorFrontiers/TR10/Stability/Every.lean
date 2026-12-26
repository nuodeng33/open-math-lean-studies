module

public import TensorFrontiers.TR10.Stability.Ordinary
public import TensorFrontiers.TR10.Stability.Rigid
public import TensorFrontiers.TR10.Stability.Cancel
public import TensorFrontiers.TR10.RationalExample

/-! The separation occurs at minimal border rank in every sufficiently large dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Stability

open Cubic

variable {ι κ : Type}

open Cubic.Instance

/-- A rational cubic with the required ordinary and symmetric properties,
possibly described in a redundant coordinate space. -/
inductive Witness (r : ℕ) : Prop where
  | make {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
      {T : Cube I} {p : K → I → ℂ} {c : K → ℂ}
      (card : Fintype.card K = r) (hr : Rigid T p c) (hq : OverQ T)
      (hs : Permutes T) (ho : OrdinaryLimit T K) (hp : ¬ PowerLimit T K)

theorem Witness.next {r : ℕ} (w : Witness r) : Witness (r+1) := by
  cases w with
  | make card hr hq hs ho hp =>
    have h := rigid_add hr
    refine .make ?_ h (rational_add hq) (permutes_add hs) (ordinary_add ho) (fun e => hp (cancel h e))
    simp only [Fintype.card_sum,Fintype.card_unit,card]

theorem first : Witness 9215 := by
  have g := exampleData.geometry
  have hu := exampleData.data.upper coordinates
  refine .make (Fintype.card_fin _) g ?_ (permutes_of coordinates hu.2)
    ((ordinary_iff coordinates).mp hu.1) ?_
  · intro i j k
    obtain ⟨z,hz⟩ := arithmetic_witness ![coordinates.symm i,coordinates.symm j,coordinates.symm k]
    exact ⟨z,by simpa [tensor,encode] using hz⟩
  rintro ⟨w,q,h⟩
  obtain ⟨u,A,hu,hA⟩ := Normalize.matched g h
  exact exampleData.certificate.no_escape (Normalize.escape_of_matched g hu hA)

theorem all_sizes {m : ℕ} (hm : 9215 ≤ m) : Witness m := by
  induction m, hm using Nat.le_induction with
  | base => exact first
  | succ _ _ ih => exact ih.next

theorem concise_of_witness {m : ℕ} (h : Witness m) :
    ∃ U : Tensor 3 m, (∀ a, ∃ z : ℚ, (z : ℂ) = U a) ∧ Symmetric U ∧ Concise U ∧
      (∀ r, Border U r ↔ m ≤ r) ∧ ¬ SymBorder U m := by
  cases h with
  | @make I K fi fk dk T p c card hr hq hs ho hn =>
    subst m
    let e := (Fintype.equivFin I).symm
    have hb := (ordinary_iff e).mpr ho
    have hd := hr.dimension_eq e hb
    have ht := Upper.symmetric_of_swaps e T hs.1 hs.2
    obtain ⟨row,_,hu,hc,_,hp,hw⟩ := Compress.image ht hd
    refine ⟨Compress.select row (encode e T),?_,hu,hc,
      fun r => (hp r).trans (Compress.exact_border hb hd.ge r),?_⟩
    · intro a
      exact hq _ _ _
    exact fun x => hn (Normalize.initial e T ((hw _).mp x))

/-- Each variable is essential. For every dimension in the range the
ordinary complex border rank equals that dimension, and the symmetric
complex border rank is strictly larger. -/
theorem every_dimension {m : ℕ} (hm : 9215 ≤ m) :
    ∃ U : Tensor 3 m, (∀ a, ∃ z : ℚ, (z : ℂ) = U a) ∧ Symmetric U ∧ Concise U ∧
      IsLeast (ordinaryBudgets U) m ∧
      ∃ s : ℕ, IsLeast (symmetricBudgets U) s ∧ m < s ∧ s ≤ 4*m := by
  obtain ⟨T,hq,hs,hc,ho,hn⟩ := concise_of_witness (all_sizes hm)
  have h (r : ℕ) : r ∈ ordinaryBudgets T ↔ m ≤ r :=
    (TR10.ordinary_iff T r).trans (ho r)
  have hup : 4*m ∈ symmetricBudgets T :=
    (symmetric_iff T _).mpr (polarize hs ((ho m).mpr le_rfl))
  have hex : ∃ i, i ∈ symmetricBudgets T := ⟨_,hup⟩
  have hmin : IsLeast (symmetricBudgets T) (Nat.find hex) :=
    ⟨Nat.find_spec hex,fun i hi => Nat.find_min' hex hi⟩
  refine ⟨T,hq,hs,hc,⟨(h m).mpr le_rfl,fun i hi => (h i).mp hi⟩,_,hmin,?_,hmin.2 hup⟩
  exact lt_of_not_ge (fun hle => hn (((symmetric_iff T _).mp hmin.1).mono hle))

end TensorFrontiers.TR10.Stability
