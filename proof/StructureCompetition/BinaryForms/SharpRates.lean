module

public import StructureCompetition.BinaryForms.DiagonalClass

/-! The pointwise quadratic descent theorem and the matching cubic lower and upper bounds, in every degree d at least three. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d q : ℕ} {P : ℝ[X]}

theorem Improves.not_local (h : Improves d P q) : ¬LocalMinimum d P := by
  obtain ⟨c,hc,h⟩ := h
  rintro ⟨_,_,r,hr,hm⟩
  obtain ⟨δ,hδ,hd⟩ := (h.and (Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hr))).exists
  obtain ⟨Q,hq,hn,hs,hv⟩ := hδ
  have he : energy d (Q-P)<r := by
    rw [←bombieri_sq,←Real.sq_sqrt hr.le]
    exact pow_lt_pow_left₀ (hs.trans_lt hd.2) (bombieri_nonneg _ _) (by decide)
  exact (hm Q hq hn he).not_gt (sub_pos.mp ((mul_pos hc (pow_pos hd.1 q)).trans_le hv))

theorem cubic_bound (hp : Form d P) (hn : P≠0) (he : CubicException d P) :
    ImprovementLimit d P 3 := by
  obtain ⟨rfl,he⟩ := he
  obtain ⟨a,b,e,_,hv,h⟩ := he.model.symm
  obtain ⟨hf,hu,_⟩ := he.normal
  have ht := scale_unit diagonal_pair.normal.2.1 hu hv h
  have hm : Motion 3 a b e ((spectral 3 P)⁻¹ • P) diagonalCubic := h
  have hs := (spectral_pos hp hn).ne'
  have hl := (hm.limit ht hv hf diagonal_pair.normal.1 diagonal_limit).scale hs
  rwa [smul_inv_smul₀ hs] at hl

theorem ImprovementLimit.no_quadratic (h : ImprovementLimit d P 3) : ¬Improves d P 2 := by
  obtain ⟨C,hC,h⟩ := h
  rintro ⟨c,hc,g⟩
  obtain ⟨δ,hδ,hg,hd⟩ := (h.and (g.and (Ioo_mem_nhdsGT (div_pos hc hC)))).exists
  obtain ⟨Q,hq,hn,hs,hv⟩ := hg
  have hi := hv.trans (hδ Q hq hn hs)
  have he := mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hd.2) (sq_pos_of_pos hd.1)
  linarith only [he,hi]

theorem quadratic_iff (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    Improves d P 2 ↔ ¬LocalMinimum d P ∧ ¬CubicException d P :=
  ⟨fun h => ⟨h.not_local,fun he => (cubic_bound hp hn he).no_quadratic h⟩,
    fun h => quadratic_rate hd hp hn h.1 h.2⟩

theorem exact_cubic (hp : Form d P) (hn : P≠0) (he : CubicException d P) :
    ∃ c C r : ℝ, 0<c ∧ 0<C ∧ 0<r ∧ ∀ δ∈Ioc (0:ℝ) r,
      (∃ Q, Form d Q ∧ Q≠0 ∧ bombieri d (Q-P)≤δ ∧ c*δ^3≤ratio d P-ratio d Q) ∧
      ∀ Q, Form d Q → Q≠0 → bombieri d (Q-P)≤δ → ratio d P-ratio d Q≤C*δ^3 := by
  obtain ⟨c,hc,h⟩ := cubic_rate hp hn he
  obtain ⟨C,hC,g⟩ := cubic_bound hp hn he
  obtain ⟨r,hr,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.and g)
  exact ⟨c,C,r,hc,hC,hr,fun _ hδ => hv hδ⟩

end
end StructureCompetition.BinaryForms
