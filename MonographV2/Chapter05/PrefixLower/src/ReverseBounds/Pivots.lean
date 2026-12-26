module

public import ReverseBounds.Apply

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {V : Space K} {P : Finset ℕ} {p q : K[X]}

/-- Actual leading degrees, retaining the constant row, excluding the zero polynomial. -/
def Pivots (V : Space K) (P : Finset ℕ) : Prop :=
  ∀ j : ℕ, j ∈ P ↔ ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = j

theorem Pivots.mem (h : Pivots V P) (hp : p ∈ V) (hn : p ≠ 0) : p.natDegree ∈ P :=
  (h _).mpr ⟨p,hp,hn,rfl⟩

theorem pivot_inputs (K : Type) [Field K] : Pivots (inputs K) {0,1} := by
  intro j
  constructor
  · rw [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact ⟨1,Submodule.subset_span (by simp),one_ne_zero,natDegree_one⟩
    exact ⟨X,Submodule.subset_span (by simp),X_ne_zero,natDegree_X⟩
  rintro ⟨p,hp,_,rfl⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  have := inputs_degree_le_one p hp
  omega

theorem Pivots.augment (h : Pivots V P) (hp : p ≠ 0) (fresh : p.natDegree ∉ P) :
    Pivots (adjoin V p) (insert p.natDegree P) := by
  intro j
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl|hj)
    · exact ⟨_,new_mem V p,hp,rfl⟩
    obtain ⟨q,hq,hn,rfl⟩ := (h _).mp hj
    exact ⟨q,old_mem hq,hn,rfl⟩
  rintro ⟨q,hq,hn,rfl⟩
  obtain ⟨x,hx,c,rfl⟩ := split_mem hq
  by_cases hc : c = 0
  · simp only [hc,zero_smul,add_zero] at hn ⊢
    exact Or.inr (h.mem hx hn)
  have he : (c • p).natDegree = p.natDegree := natDegree_smul p hc
  by_cases hz : x = 0
  · rw [hz,zero_add]
    exact Or.inl he
  have hx' := h.mem hx hz
  have hne : x.natDegree ≠ p.natDegree := fun eq => fresh (eq ▸ hx')
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact Or.inl ((natDegree_add_eq_right_of_natDegree_lt (lt.trans_eq he.symm)).trans he)
  rw [natDegree_add_eq_left_of_natDegree_lt (he.trans_lt gt)]
  exact Or.inr hx'

lemma adjoin_sub (p : K[X]) (h : q ∈ V) : adjoin V p = adjoin V (p-q) := by
  have basis (V W : Space K) (a : K[X]) (hv : V ≤ W) (ha : a ∈ W) : adjoin V a ≤ W :=
    sup_le hv ((Submodule.span_singleton_le_iff_mem ..).mpr ha)
  apply le_antisymm
  · exact basis _ _ _ le_sup_left (by
      simpa using (adjoin V (p-q)).add_mem (new_mem _ _) (old_mem h))
  exact basis _ _ _ le_sup_left ((adjoin V p).sub_mem (new_mem _ _) (old_mem h))

theorem Pivots.reduce (h : Pivots V P) (hp : p ∉ V) :
    ∃ q ∈ V, (p-q).natDegree ∉ P ∧ (p-q).natDegree ≤ p.natDegree ∧
      Pivots (adjoin V p) (insert (p-q).natDegree P) := by
  classical
  have ex : ∃ n : ℕ, ∃ q ∈ V, (p-q).natDegree = n :=
    ⟨_,0,V.zero_mem,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec ex
  have low (v : K[X]) (hv : v ∈ V) : (p-q).natDegree ≤ (p-v).natDegree :=
    eq.trans_le (Nat.find_min' ex ⟨v,hv,rfl⟩)
  have nz : p-q ≠ 0 := fun e => hp ((sub_eq_zero.mp e).symm ▸ hq)
  have fresh : (p-q).natDegree ∉ P := by
    intro old
    obtain ⟨w,hw,wn,we⟩ := (h _).mp old
    let c := (p-q).leadingCoeff / w.leadingCoeff
    have cn : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr nz) (leadingCoeff_ne_zero.mpr wn)
    have hd : (p-q).degree = (c • w).degree := by
      rw [degree_eq_natDegree nz,degree_eq_natDegree (smul_ne_zero cn wn),natDegree_smul w cn,we]
    have hl : (p-q).leadingCoeff = (c • w).leadingCoeff := by
      rw [smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C]
      exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr wn)).symm
    have ht := degree_sub_lt_left hd nz hl
    rw [← sub_add_eq_sub_sub,degree_eq_natDegree nz] at ht
    have hmem := V.add_mem hq (V.smul_mem c hw)
    have nn : p - (q+c • w) ≠ 0 := fun e => hp ((sub_eq_zero.mp e).symm ▸ hmem)
    exact (low _ hmem).not_gt ((natDegree_lt_iff_degree_lt nn).mpr ht)
  refine ⟨q,hq,fresh,by simpa using low 0 V.zero_mem,?_⟩
  rw [adjoin_sub p hq]
  exact h.augment nz fresh

end
end MultiplicationBudget.ReverseBounds
