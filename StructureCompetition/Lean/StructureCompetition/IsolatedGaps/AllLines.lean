module

public import StructureCompetition.IsolatedGaps.Lines

/-! The tilted slope families also supply full lines and free quadratic readouts. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

lemma slope_inc (t : ℝ) : slopeLow t ≤ slopeOld t :=
  fun _ hp => old_mem (old_mem (old_mem (old_mem (old_mem hp))))

lemma head56_shift {Y : ℝ[X]} {z g : ℝ} (h : Head .eight Y z 1 g)
    {p : ℝ[X]} {t : ℝ} (hp : p ∈ slopeOld t) : Head .eight (Y+p) z 1 g := by
  have hh := slope_bound28 t _ hp
  have ha (i : ℕ) (hi : 28 < i) : (Y+p).coeff i = Y.coeff i := by
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hh.trans_lt hi),add_zero]
  exact ⟨add_short h.1 (hh.trans_lt (by decide)),(ha _ (by decide)).trans h.2.1,
    (ha _ (by decide)).trans h.2.2.1,(ha _ (by decide)).trans h.2.2.2⟩

lemma extra_shifts {u : Normal56} (h : extra56 u) :
    ∃ t, ∀ p ∈ slopeLow t, ∃ v, extra56 v ∧ value56 u+p = value56 v := by
  have hu := encode_head .eight 1 u
  rcases h with ⟨t,ht,b,hb,s,hs⟩|⟨α,μ,ν,r,s,hα,hμ,hν,hr,hp,ht,he⟩
  · refine ⟨t,?_⟩
    intro p hp
    have hm := slope_inc t hp
    have hh := head56_shift hu hm
    have hw : value56 (decode .eight (value56 u+p)) = value56 u+p := hh.encode_decode
    refine ⟨_,Or.inl ⟨t,ht,b,hb,s,?_⟩,hw.symm⟩
    rw [hw]
    exact (fixedSpace t b s).add_mem hs (old_mem hm)
  refine ⟨α*s,?_⟩
  intro p hq
  have hm := slope_inc _ hq
  have hh := head56_shift hu hm
  have hw : value56 (decode .eight (value56 u+p)) = value56 u+p := hh.encode_decode
  refine ⟨_,Or.inr ⟨α,μ,ν,r,s,hα,hμ,hν,hr,hp,ht,?_⟩,hw.symm⟩
  rw [hw]
  exact he.readout hu.top hh.top ((augment _ _).add_mem (new_mem _ _) (old_mem hm))

theorem slope_line {x : VectorAt Level.eight.degree} (h : x ∈ slopeSet) :
    HasLine slopeSet x := by
  obtain ⟨u,hu,a,b,c,ha,hc,he⟩ := h
  obtain ⟨t,ht⟩ := extra_shifts hu
  refine ⟨(4*b+t)/a,?_⟩
  intro p hp
  obtain ⟨q,hq,hg⟩ := lift_low ha b t hp
  obtain ⟨v,hv,hw⟩ := ht (C c⁻¹*q) (mul_C_mem _ hq)
  have hd := slope_bound4 _ _ hp
  have hm : make (x+coordinates (Level.eight.degree+1) p) = make x + p := by
    rw [← show coordinates (Level.eight.degree+1) (make x) = x from read_make _ x,
      ← coordinate_add]
    have hh := make_height x
    rw [make_inv (p := make x + p) ((natDegree_add_le ..).trans_lt
      (show max (make x).natDegree p.natDegree < Level.eight.degree+1 by
        have := Level.eight.degree_pos;omega)),read_make]
  refine ⟨v,hv,a,b,c,ha,hc,?_⟩
  rw [hm,he,← hw,add_comp,C_mul_comp,hg,mul_add,← mul_assoc (C c) (C c⁻¹),
    ← map_mul,mul_inv_cancel₀ hc,C_1,one_mul]

theorem all_lines {l : Level} {c : ℝ} {x : VectorAt l.degree}
    (h : x ∈ augmented l c) : HasLine (augmented l c) x := by
  rcases h with (h|h)|h
  · exact (total_line h).mono (total_subset ..)
  · exact (genuine_line h).mono (subset_union_right.trans subset_union_left)
  cases l
  · exact (Set.notMem_empty _ h).elim
  · exact (Set.notMem_empty _ h).elim
  exact (slope_line h).mono subset_union_right

end

end StructureCompetition.IsolatedGaps
