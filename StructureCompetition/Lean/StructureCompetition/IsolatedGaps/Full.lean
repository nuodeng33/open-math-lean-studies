module

public import StructureCompetition.IsolatedGaps.Unique

/-! On the full affine image every nonzero third drop has the same canonical test. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Full (l : Level) (c : ℝ) (Y : ℝ[X]) :=
  ∃ Q, InImage l c Q ∧ Q.natDegree = l.degree ∧ Related Q Y

variable {l : Level} {Y Z Q : ℝ[X]} {c z g : ℝ}

lemma InImage.scale (h : InImage l c Y) (a : ℝ) : InImage l c (C a*Y) := by
  obtain ⟨V,hv,hy⟩ := h
  exact ⟨V,hv,mul_C_mem _ hy⟩

lemma InImage.full (h : InImage l c Y) (hd : Y.natDegree = l.degree) : Full l c Y :=
  ⟨Y,h,hd,.refl _⟩

lemma Covered.exact (h : Covered l c Y) : InImage l c Y := by
  obtain ⟨V,hv,hy⟩ := h.space
  exact ⟨V,.basic hv,hy⟩

lemma Full.change (h : Full l c Y) (hr : Related Y Z) : Full l c Z := by
  obtain ⟨Q,hq,hd,he⟩ := h
  exact ⟨Q,hq,hd,he.trans hr⟩

lemma Full.normal (hf : Full l c Y) (hy : Head l Y z 1 g) : InImage l c Y := by
  obtain ⟨Q,hq,hd,he⟩ := hf
  have hh := l.degree_pos
  have ht := nonzero_lead hd (by omega)
  let U := C ((Q.coeff l.degree)⁻¹) * Q
  have hi : InImage l c U := hq.scale _
  have hu : U.natDegree = l.degree := (natDegree_C_mul (inv_ne_zero ht)).trans hd
  have hv : U.coeff l.degree = 1 := by rw [show U = C _ * Q from rfl,coeff_C_mul,inv_mul_cancel₀ ht]
  have hr : Related U Y := (related_scale (inv_ne_zero ht) Q).symm.trans he
  rcases (extended_iff hu hv c).mp hi with ⟨a,b,h⟩|⟨a,b,h,_⟩
  · exact (one_ne_zero (zero_invariant h hy hr)).elim
  rwa [canonical_unique h (Or.inr rfl) hy hr]

theorem zero_full (hd : Y.natDegree = l.degree) (hz : betaRow l.degree Y = 0)
    (c : ℝ) : Full l c Y := by
  have hh := l.degree_pos
  have he := center_zero hd hz
  have hi : Covered l c (centered l.degree Y) := Or.inl ⟨_,_,he⟩
  exact (hi.exact.full he.degree).change (related_center (nonzero_lead hd (by omega))).symm

theorem full_iff (hd : Y.natDegree = l.degree) (hz : betaRow l.degree Y ≠ 0) (c : ℝ) :
    Full l c Y ↔ InImage l c (canonical l.degree Y) := by
  have hh := l.degree_pos
  have he := canonical_head hd hz
  have hr := related_canonical (nonzero_lead hd (by omega)) hz
  exact ⟨fun h => (h.change hr).normal he,fun h => (h.full he.degree).change hr.symm⟩

theorem every_exact (hc : 1/2 ≤ |displacement l c|) (hd : Y.natDegree = l.degree) :
    Full l c Y := by
  by_cases hz : betaRow l.degree Y = 0
  · exact zero_full hd hz c
  rw [full_iff hd hz]
  have hh := canonical_head hd hz
  exact Covered.exact (Or.inr ⟨_,_,hh,full_coverage hc hh⟩)

end

end StructureCompetition.IsolatedGaps
