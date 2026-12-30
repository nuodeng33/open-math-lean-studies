import CircuitProbe

/-! A singleton output sees every possible label, including its own. -/

namespace CircuitLabels

open Finset Equiv
noncomputable section

variable {I R : Type*} [DecidableEq I] [CommRing R]

theorem pair_shape {i j : I} {S : Finset I} (h : Hit (pair i j) S) :
    S = {i} ∨ S = {j} := by
  by_cases ij : i = j
  · subst j
    left
    ext l
    simpa [pair] using h.2.1 l (by simp [pair])
  have hi : i ∈ S ↔ j ∉ S := by
    simpa only [pair_label] using h.2.2 i (by rw [pair_label];exact Ne.symm ij)
  have sub : ∀ l ∈ S, l = i ∨ l = j := by
    intro l hl
    by_cases li : l = i
    · exact Or.inl li
    by_cases lj : l = j
    · exact Or.inr lj
    have hf : (pair i j).1 l = l := swap_apply_of_ne_of_ne li lj
    have hm := (h.2.1 l hf).mp hl
    simp [pair,ij] at hm
  by_cases hj : j ∈ S
  · right
    ext l
    rw [mem_singleton]
    constructor
    · intro hl
      rcases sub l hl with e|e
      · exact ((hi.mp (e ▸ hl)) hj).elim
      · exact e
    · exact fun e => e.symm ▸ hj
  · left
    ext l
    rw [mem_singleton]
    constructor
    · intro hl
      exact (sub l hl).resolve_right (fun e => hj (e ▸ hl))
    · exact fun e => e.symm ▸ (hi.mpr hj)

variable [Fintype I]

theorem only_pairs (i : I) (a : Row I → R) (q : I → I → R) :
    table a {i} q = ∑ j, a (pair i j) * q i j := by
  classical
  unfold table
  let T := univ.image (pair i)
  have ht : T ⊆ univ := subset_univ _
  rw [←sum_subset ht]
  · have hi : Set.InjOn (pair i) ↑(univ : Finset I) := by
      intro j _ k _ he
      simpa using congrArg (fun m : Row I => m.1 i) he
    rw [show T = univ.image (pair i) from rfl,sum_image hi]
    apply sum_congr rfl
    intro j _
    simp [weight,pair_hit]
  · intro m _ hn
    have hh : ¬Hit m {i} := fun h => hn (mem_image.mpr ⟨m.1 i,mem_univ _,(hit_pair h).symm⟩)
    simp [weight,hh]

def Invisible (a : Row I → R) :=
  ∀ S q, Centered S q → table a S q = 0

theorem common_row {a : Row I → R} (h : Invisible a) (i j k : I) :
    a (pair i j) = a (pair i k) := by
  let q : I → I → R := fun _ r =>
    (if j = r then 1 else 0) - (if k = r then 1 else 0)
  have ht : Centered {i} q := by
    intro l _
    simp [q,sum_sub_distrib]
  have h0 := h _ _ ht
  rw [only_pairs] at h0
  simpa [q,mul_sub,sum_sub_distrib,mul_ite,sub_eq_zero] using h0

theorem common_slope {a : Row I → R} (h : Invisible a) (r i j : I) :
    a (pair i j) = a (pair r r) := by
  rw [common_row h i j r,pair_symm i r,common_row h r i r]

end
end CircuitLabels
