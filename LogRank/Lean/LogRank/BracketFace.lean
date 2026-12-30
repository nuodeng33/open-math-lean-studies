module

public import LogRank.EchoGeometry

/-! Subtract one fixed ray of the sampled cone until the first
coordinate becomes tight. The permitted coefficient includes zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


/-- A cone specified by weak inequalities on a finite list. -/
def agrees (S P : Finset Y) (v : Y → ℝ) :=
  ∀ i ∈ S, (i ∈ P → 0 ≤ v i) ∧ (i ∉ P → v i ≤ 0)

theorem align {i : Y} (hv : agrees S P v) (hw : agrees S P w) (hi : i ∈ S) :
    0 ≤ v i * w i := by
  by_cases h : i ∈ P
  · exact mul_nonneg ((hv i hi).1 h) ((hw i hi).1 h)
  exact mul_nonneg_of_nonpos_of_nonpos ((hv i hi).2 h) ((hw i hi).2 h)

theorem pos_scale (hw : agrees S P w) {c : ℝ} (hc : 0 ≤ c) :
    agrees S P (c • w) := by
  intro i h
  rw [Pi.smul_apply,smul_eq_mul]
  exact ⟨fun h' => mul_nonneg hc ((hw i h).1 h'),
    fun h' => mul_nonpos_of_nonneg_of_nonpos hc ((hw i h).2 h')⟩

theorem pivot (hv : agrees S P v) (hw : agrees S P w)
    (h : ∃ i ∈ S, w i ≠ 0) :
    ∃ i ∈ S, w i ≠ 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ (v - c • w) i = 0 ∧
      agrees S P (v - c • w) := by
  let A := S.filter fun i => w i ≠ 0
  obtain ⟨l,hl,hn⟩ := h
  obtain ⟨i,hi,hmin⟩ := exists_min_image A (fun j => v j / w j)
    ⟨l,mem_filter.mpr ⟨hl,hn⟩⟩
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  let c := v i / w i
  refine ⟨i,hi,hn,c,?_,?_,?_⟩
  · exact div_nonneg_iff.mpr (by
      by_cases h : i ∈ P
      · exact .inl ⟨(hv i hi).1 h,(hw i hi).1 h⟩
      exact .inr ⟨(hv i hi).2 h,(hw i hi).2 h⟩)
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ hn).symm
  intro j hj
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hz : w j = 0
  · rw [hz,mul_zero,sub_zero]
    exact hv j hj
  have hm : c ≤ v j/w j := hmin j (mem_filter.mpr ⟨hj,hz⟩)
  exact ⟨fun h => sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne ((hw j hj).1 h) (Ne.symm hz))).mp hm),
    fun h => sub_nonpos.mpr ((le_div_iff_of_neg (lt_of_le_of_ne ((hw j hj).2 h) hz)).mp hm)⟩

end LogRank.Bracket
