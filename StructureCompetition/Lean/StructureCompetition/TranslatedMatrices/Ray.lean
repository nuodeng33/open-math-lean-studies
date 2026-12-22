module

public import StructureCompetition.TranslatedMatrices.Mixture

/-! All summands of a rank-one total lie on one explicit nonnegative ray. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n} {B : Mat n}

lemma support_entry {j : Fin n} (B : Mat n) : B.col j ∈ support B := by
  refine ⟨axis j,?_⟩
  rw [mulVecLin_apply,axis,Matrix.mulVec_single_one]

lemma rank_one_column (hw : finrank ℝ W = 1) (i : Index W) {x : Vec n} (hx : x ∈ W) :
    x = x i.val • column i := by
  have hh : (pivots W).card = 1 := (pivot_card W).trans hw
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hh
  have e (k : Index W) : k.val = j :=
    Finset.mem_singleton.mp (hj ▸ k.property)
  have h := interpolate_eq hx
  unfold interpolate at h
  rw [Finset.sum_eq_single i] at h
  · exact h.symm
  · exact fun k _ hki => (hki (Subtype.ext ((e k).trans (e i).symm))).elim
  simp

lemma rank_one_factor (hw : finrank ℝ W = 1) (i : Index W) (hs : B.IsSymm)
    (hp : B.PosSemidef) (hb : support B ≤ W) :
    ∃ c ≥ (0:ℝ), B = c • vecMulVec (column i) (column i) := by
  have he (u v : Fin n) : B u v = B i.val v * column i u :=
    congrFun (rank_one_column hw i (hb (support_entry (j := v) B))) u
  have hc : 0 ≤ B i.val i.val := by
    have hh := (psd_iff hs).mp hp (axis i.val)
    rw [quad,pair,axis_left,axis,mulVec_single_one] at hh
    exact hh
  refine ⟨B i.val i.val,hc,?_⟩
  ext u v
  have ht : B i.val v = B v i.val := congrArg (fun A => A i.val v) hs.eq.symm
  rw [he u v,ht,he v i.val,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  ring

theorem rank_one {ι : Type*} [Fintype ι] {A : ι → Mat n} {κ : ℝ}
    (hk : 2 < κ) (hs : ∀ i, (A i).IsSymm) (ha : ∀ i, Lower (A i) κ)
    (hr : (∑ i, A i).rank = 1) :
    ∃ v : Vec n, v ≠ 0 ∧ ∀ i, ∃ c ≥ (0:ℝ), A i = c • vecMulVec v v := by
  let W := support (∑ i, A i)
  have hw : finrank ℝ W = 1 := (support_rank _).trans hr
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (pivots W).card by rw [pivot_card,hw]; decide)
  let a : Index W := ⟨j,hj⟩
  refine ⟨column a,?_,?_⟩
  · intro he
    have hh := (column_leads a).1
    simp [he] at hh
  intro i
  obtain ⟨hp,hb⟩ := (mixture (by linarith : 0 < κ) hs ha i).2.2 (by rw [hr]; norm_num; linarith)
  exact rank_one_factor hw a (hs i) hp hb

end

end StructureCompetition.TranslatedMatrices
