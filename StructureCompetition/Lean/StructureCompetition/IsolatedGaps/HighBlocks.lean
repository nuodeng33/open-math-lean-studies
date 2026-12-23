module

public import StructureCompetition.IsolatedGaps.Strong

/-! Every permitted variable-slope solution is present in the enhanced model, including the zero slice. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {z β g : ℝ}

theorem extra_mem (h : Head .eight Y z 1 g)
    (he : (∃ t ∈ fourSlopes, FixedHit t Y) ∨ Moves 1 Y) :
    coordinates (Level.eight.degree+1) Y ∈ thick .eight := by
  have hv : value56 (decode .eight Y) = Y := h.encode_decode
  refine ⟨decode .eight Y,?_,?_⟩
  · simpa only [extra56,fixedRegion,Set.mem_ofPred_eq,hv] using he
  rw [make_inv (Nat.lt_succ_of_le h.degree.le),hv]
  exact Related.refl _

theorem moving_mem (h : Head .eight Y z β g) (hm : Moves β Y) (c : ℝ) :
    coordinates (Level.eight.degree+1) Y ∈ baseSet .eight c ∪ thick .eight := by
  have ht := fixed_third h
  by_cases he : β = 0
  · exact Or.inl (zero_full h.degree (ht.trans he) c).mem
  let a := root3 β
  have ha : a ≠ 0 := root3_ne he
  have hv : β/a^3 = 1 := by rw [show a^3 = β from cube_root3 _,div_self he]
  let Z := dilate Level.eight.degree a Y
  have hz : Moves 1 Z := by
    have hx := hm.dilate ha
    rw [hv] at hx
    exact hx
  have hh : Head .eight Z (Z.coeff 54) 1 (Z.coeff 51) := by
    refine ⟨dilate_block (l := .eight) h.1 ha,rfl,?_,rfl⟩
    change (dilate Level.eight.degree a Y).coeff (Level.eight.degree-3) = 1
    rw [dilate_row _ ha _ (by decide),h.2.2.1,hv]
  have hd : value56 (decode .eight Z) = Z := hh.encode_decode
  refine Or.inr ⟨decode .eight Z,Or.inr (by rw [hd];exact hz),?_⟩
  rw [hd,make_inv (Nat.lt_succ_of_le h.degree.le)]
  exact (related_dilate _ ha _).symm

theorem large_block {R : ℝ} (h : Head .eight Y z β g)
    (hr : 0 < R) (hβ : |β| < (R/4)^3)
    (hy : R^53 ≤ |Y.coeff 3| ∨ R^52 ≤ |Y.coeff 4| ∨ R^51 ≤ |Y.coeff 5|) (c : ℝ) :
    RegularMove β Y 1 ∧ RegularMove β Y (-1) ∧
      coordinates (Level.eight.degree+1) Y ∈ baseSet .eight c ∪ thick .eight := by
  have ha : Signed 1 := .inl rfl
  have hb : Signed (-1) := .inr rfl
  have hp := far_moves ha hr hβ hy
  exact ⟨hp,far_moves hb hr hβ hy,moving_mem h (hp.moves ha) c⟩

theorem genuine_mem {p : ℝ[X]} {l m : Level} (h : l.budget ≤ m.budget)
    (P : Prefix) (W : Reg) (hw : Program (actual l P) (m.budget-l.budget) W)
    (hp : p ∈ W) (hd : p.natDegree = m.degree) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    coordinates (m.degree+1) (p.comp (affine a b)) ∈ genuine m := by
  have ht := m.degree_pos
  exact ⟨l,h,p,⟨P,W,hw,hp⟩,hd,nonzero_lead hd (by omega),a,b,ha,rfl⟩

end

end StructureCompetition.IsolatedGaps
