module

public import StructureCompetition.SemiGeometry.Parameters

/-! A simple zero is trapped by signs at two nearby fixed endpoints. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Polynomial
open scoped Polynomial Classical
noncomputable section

variable {R : Type*} [CommRing R] {x y : R →+* ℝ} {q : R[X]}
variable {B : Finset R[X]} {a b s t l r d : ℝ}

lemma derivative_sign (hf : Full B) (hd : derivative q ∈ B)
    (ha : Match B x t y a) (hb : Match B x t y b) (hab : a < b) :
    SameSign (value x t (derivative q)) (value y b q - value y a q) := by
  obtain ⟨z,hz,he⟩ := slope_match (p := q.map y) hab
  rw [derivative_map] at he
  exact (hf.member_segment ha hb (mem_uIcc.mpr (.inl ⟨hz.1.le,hz.2.le⟩)) _ hd).trans he.symm

lemma fixed_on_cell (hf : Full B) (hd : derivative q ∈ B)
    (ha : Match B x t y a) (hb : Match B x t y b) (h : value x t (derivative q) = 0) :
    value y a q = value y b q := by
  rcases lt_trichotomy a b with h'|h'|h'
  · exact (sub_eq_zero.mp ((derivative_sign hf hd ha hb h').zero.mp h)).symm
  · rw [h']
  exact sub_eq_zero.mp ((derivative_sign hf hd hb ha h').zero.mp h)

lemma opposite {u v : ℝ} (hu : SameSign d u) (hv : SameSign d v) (hn : d ≠ 0)
    (he : v = -u) : False := by
  unfold SameSign at hu hv
  grind

lemma trapped (hf : Full B) (hd : derivative q ∈ B)
    (hn : value x t (derivative q) ≠ 0) (ha : Match B x t y a) (hb : Match B x t y b)
    (ha' : a ∈ Ioo l r) (hz : value y b q = 0)
    (hl : SameSign (value x t (derivative q)) (-value y l q))
    (hr : SameSign (value x t (derivative q)) (value y r q)) : b ∈ Ioo l r := by
  constructor
  · by_contra! h
    rcases h.eq_or_lt with rfl|h'
    · exact hl.ne.mp hn (by rw [hz,neg_zero])
    have hc := hf.member_segment hb ha (mem_uIcc.mpr (.inl ⟨h,ha'.1.le⟩))
    apply opposite hl (derivative_sign hf hd hb hc h') hn
    rw [hz,sub_zero,neg_neg]
  by_contra! h
  rcases h.eq_or_lt with rfl|h'
  · exact hr.ne.mp hn hz
  have hc := hf.member_segment ha hb (mem_uIcc.mpr (.inl ⟨ha'.2.le,h⟩))
  apply opposite hr (derivative_sign hf hd hc hb h') hn
  rw [hz,zero_sub]

end

end StructureCompetition.SemiGeometry
