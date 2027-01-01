import FaceSelectWall
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.LinearAlgebra.Dimension.Finite

/-! A maximal number of active inequalities forces all the others on the whole
nonvanishing semigroup, not merely on a minimal face. -/

namespace FaceSelect

variable {I D : Type*} [Fintype I] [AddCommMonoid D]
  {M : Set D} {L : I → D →+ ℤ} {Z : Set I}

theorem extend_wall (hm : Closed M) {d e : D} (hd : d ∈ M) (he : e ∈ M)
    (hf : Feasible L Z d) (ht : ∀ i ∈ tight L d, L i e = 0)
    (hneg : ∃ i, L i e < 0) :
    ∃ u ∈ M, Feasible L Z u ∧ (tight L d).card < (tight L u).card := by
  obtain ⟨a, b, ha, hb, hpos, j, hj, heq⟩ := first_wall
    (fun i => L i d) (fun i => L i e) hf.1
    (fun i h => ht i ((mem_tight L d i).mpr h)) hneg
  let u := a • d + b • e
  have hu (i : I) : L i u = (a : ℤ) * L i d + (b : ℤ) * L i e := by
    unfold u
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have ht' (i : I) (hi : L i d = 0) : L i u = 0 := by
    rw [hu, ht i ((mem_tight L d i).mpr hi), hi, mul_zero, mul_zero, add_zero]
  refine ⟨u, hm (hm.multiple hd ha) (hm.multiple he hb), ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [hu]
    exact hpos i
  · exact fun i hi => ht' i (hf.2 i hi)
  · apply Finset.card_lt_card
    have hs : tight L d ⊆ tight L u :=
      fun i hi => (mem_tight L u i).mpr (ht' i ((mem_tight L d i).mp hi))
    apply (Finset.ssubset_iff_of_subset hs).mpr
    exact ⟨j, (mem_tight L u j).mpr ((hu j).trans heq),
      fun h => hj ((mem_tight L d j).mp h)⟩

theorem maximize (h : ∃ d ∈ M, Feasible L Z d) :
    ∃ d ∈ M, Feasible L Z d ∧
      ∀ u ∈ M, Feasible L Z u → (tight L u).card ≤ (tight L d).card := by
  classical
  let A := tight L '' {d | d ∈ M ∧ Feasible L Z d}
  obtain ⟨e, he, hf⟩ := h
  have hn : A.Nonempty := ⟨_, e, ⟨he, hf⟩, rfl⟩
  obtain ⟨_, ⟨d, ⟨hd, hfd⟩, rfl⟩, hm⟩ := Set.exists_max_image A
    Finset.card (Set.toFinite A) hn
  exact ⟨d, hd, hfd, fun u hu hfu => hm _ ⟨u, ⟨hu, hfu⟩, rfl⟩⟩

theorem all_active (hm : Closed M) (h : ∃ d ∈ M, Feasible L Z d) :
    ∃ d ∈ M, Feasible L Z d ∧
      ∀ e ∈ M, (∀ i ∈ tight L d, L i e = 0) → Feasible L Z e := by
  obtain ⟨d, hd, hf, hmax⟩ := maximize h
  refine ⟨d, hd, hf, ?_⟩
  intro e he ht
  refine ⟨?_, fun i hi => ht i ((mem_tight L d i).mpr (hf.2 i hi))⟩
  intro i
  by_contra hni
  obtain ⟨u, hu, hfu, hlt⟩ := extend_wall hm hd he hf ht ⟨i, lt_of_not_ge hni⟩
  exact (not_lt_of_ge (hmax u hu hfu)) hlt

end FaceSelect
