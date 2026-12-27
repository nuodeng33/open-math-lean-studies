module

public import LogRank.RealMenu

/-! A union of arbitrary low-dimensional linear spaces can be
replaced, at sufficiently small error, by an exact union of spans
of actual Boolean rows. No chosen generators for the approximating
spaces are required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.RealMenu

open StructureCompetition

variable {X Y : Type} [Fintype Y] {q : ℕ}

/-- Radius for rounding arbitrary low-dimensional linear spaces. -/
def freeRadius (q : ℕ) : ℝ := radius q / ((q+1 : ℕ) : ℝ)

theorem freeRadius_pos (q : ℕ) : 0 < freeRadius q :=
  div_pos (radius_pos q) (Nat.cast_pos.mpr (Nat.succ_pos _))

/-- Small perturbations of q+1 independent Boolean rows stay
independent. Normalize a putative relation on the perturbed rows at
the largest coefficient. This would put the corresponding Boolean
row too close to the span of the others. -/
theorem independent_approx (f : Fin (q+1) → Y → Bool)
    (hi : LinearIndependent ℝ (bitMatrix f).row) (z : Fin (q+1) → Y → ℝ)
    (hz : ∀ i, dist ((bitMatrix f).row i) (z i) < freeRadius q) :
    LinearIndependent ℝ z := by
  let v := (bitMatrix f).row
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hne
  obtain ⟨p,hp,hmax⟩ := Finset.univ.exists_max_image (fun t => |c t|) Finset.univ_nonempty
  have hp' : 0 < |c p| := (abs_pos.mpr hne).trans_le (hmax i (Finset.mem_univ _))
  let a (j) := (c p)⁻¹ * c j
  have ha (j) : |a j| ≤ 1 := by
    unfold a
    rw [abs_mul,abs_inv,← div_eq_inv_mul]
    exact div_le_one_of_le₀ (hmax j (Finset.mem_univ _)) hp'.le
  have he : ∑ j, a j • z j = 0 := by
    simp only [a,mul_smul,← Finset.smul_sum,hc,smul_zero]
  let S := (Finset.univ : Finset (Fin (q+1))).erase p
  have hS : Thin f q S := by
    apply (Matrix.rank_le_card_height _).trans
    rw [Fintype.card_coe,Finset.card_erase_of_mem hp,Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel]
  have hn : v p ∉ rowSpace f S := by
    apply mt (fun h => ?_) (hi.notMem_span p)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,(Finset.mem_erase.mp j.property).1,rfl⟩
  let w := -(∑ j ∈ S, a j • v j)
  have hw : w ∈ rowSpace f S :=
    Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (row_mem f hj))
  have hm : v p - w = ∑ j, a j • (v j - z j) := by
    simp only [smul_sub,Finset.sum_sub_distrib,he,sub_zero]
    rw [← Finset.add_sum_erase _ _ hp,show a p = 1 from inv_mul_cancel₀
      (abs_pos.mp hp'),one_smul]
    exact sub_neg_eq_add _ _
  have hd : radius q ≤ dist (v p) w := row_distance hS hn hw
  rw [dist_eq_norm,hm] at hd
  apply hd.not_gt
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    _ < ∑ _j : Fin (q+1), freeRadius q := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans_lt
        (by rw [← dist_eq_norm]; exact hz j)
    _ = radius q := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,freeRadius,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

/-- A single arbitrary real subspace can uniformly approximate only
a set of actual rows whose rank is at most its dimension budget. -/
theorem thin_of_approx {f : X → Y → Bool} {S : Finset X}
    (L : Submodule ℝ (Y → ℝ)) (hL : Module.finrank ℝ L ≤ q)
    (h : ∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < freeRadius q) :
    Thin f q S := by
  let M := bitMatrix (strip f S)
  change M.rank ≤ q
  by_contra! hn
  have hk : q+1 ≤ M.transpose.rank := by rw [Matrix.rank_transpose]; exact hn
  obtain ⟨c,hc,_⟩ := code_columns M.transpose
  let e := Fin.castLEEmb hk
  let g (i : Fin (q+1)) := f (c (e i)).val
  have hi : LinearIndependent ℝ (bitMatrix g).row := hc.comp e e.injective
  have h' (i : Fin (q+1)) := h (c (e i)).val (c (e i)).property
  choose z hz hd using h'
  have he := independent_approx g hi z hd
  have hle : Submodule.span ℝ (Set.range z) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have hb := (Submodule.finrank_mono hle).trans hL
  rw [finrank_span_eq_card he,Fintype.card_fin] at hb
  exact Nat.not_succ_le_self q hb

end LogRank.RealMenu
