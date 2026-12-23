module

public import StructureCompetition.IsolatedGaps.LocalChart

/-! An open normalized miss gives an open ordinary coefficient miss after all admissible products. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter MeasureTheory
open scoped Polynomial
noncomputable section

variable {l : Level} {x : VectorAt l.degree} {c : ℝ}

lemma local_test (ht : (make x).coeff l.degree ≠ 0) (hb : betaRow l.degree (make x) ≠ 0) :
    x ∈ baseSet l c ↔ localData l x ∈ exactImage l c := by
  have hd := leading_degree ht
  rw [base_iff,full_iff hd hb,exactImage,mem_ofPred_eq,localData,(canonical_head hd hb).encode_decode]

lemma open_at_miss (ht : (make x).coeff l.degree ≠ 0) (hb : betaRow l.degree (make x) ≠ 0)
    (h : localData l x ∉ exactImage l c) : x ∉ closure (baseSet l c) := by
  have hn : 0 < l.degree := by have := l.degree_pos;omega
  have hu := (closed_exact l c).isOpen_compl.mem_nhds h
  have hw := (localData_cont ht hb).preimage_mem_nhds hu
  rw [mem_closure_iff_frequently,not_frequently]
  filter_upwards [(coefficient_cont l.degree).continuousAt.eventually_ne ht,
    (beta_cont hn ht).eventually_ne hb,hw] with y hy he hz
  exact fun ha => hz ((local_test hy he).mp ha)

theorem miss_survives (hc : |displacement l c| < 1/2) :
    (closure (total l c))ᶜ.Nonempty := by
  obtain ⟨u,hu⟩ := (gap_iff l c).mpr hc
  let Y := encode l 1 u
  have hy := encode_head l 1 u
  let v := coordinates (l.degree+1) Y
  have he : make v = Y := make_inv (Nat.lt_succ_of_le hy.degree.le)
  have ht : (make v).coeff l.degree ≠ 0 := by rw [he,hy.top];exact one_ne_zero
  have hb : betaRow l.degree (make v) ≠ 0 := by rw [he,fixed_third hy];exact one_ne_zero
  have hg : v ∉ closure (baseSet l c) := by
    apply open_at_miss ht hb
    rw [localData,he,fixed_canonical hy,decode_encode]
    exact hu
  by_contra h
  have hs : (closure (baseSet l c))ᶜ ⊆ closure (added l) := by
    intro x hx
    have hx' : x ∈ closure (total l c) := by
      by_contra hn
      exact h ⟨x,hn⟩
    rw [total,closure_union] at hx'
    exact hx'.resolve_left hx
  have hm := interior_maximal hs isClosed_closure.isOpen_compl (show v ∈ (closure (baseSet l c))ᶜ from hg)
  rw [added_thin] at hm
  exact Set.notMem_empty v hm

end

end StructureCompetition.IsolatedGaps
