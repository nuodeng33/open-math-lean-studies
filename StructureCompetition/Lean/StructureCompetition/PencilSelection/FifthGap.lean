module

public import StructureCompetition.PencilSelection.PivotAlignment

/-!
# Extracting a quartic from the repeated sixteen

SEVEN-FLAG.md §1, fourth saving. The new reduced twelve
differs from H times a quartic L by an aligned octic. Remove
the constant of L while keeping the same shape. Neither the
fourth product nor the fifth is assumed to be a square.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {e : ℕ → ℝ[X]} {p q L w : ℝ[X]} {n : ℕ} {t : ℝ}

theorem low_aligned_const (x t : ℝ) : C x ∈ alignedRows 1 t := by
  rw [aligned_iff]
  norm_num [coeff_C]

theorem GateRows.repeated_sixteen (h : GateRows V eightPivots e)
    (hv : Program initial n V) (hp : SameRow V 8 p) (hq : SameRow V 8 q) :
    ∃ L ∈ alignedRows 1 (quarticSlope e), rowRemainder eightPivots e (p*q) - e 8*L ∈
      alignedRows 2 (quarticSlope e) := by
  obtain ⟨u,v,w,hu,hv',hm,hd,he⟩ :=
    h.repeated hv (a := 8) (by decide) (by decide) hp hq (e 8)
  have hl {f g : ℝ[X]} (hf : SameRow V 8 f) (hg : SameRow V 8 g) :
      f-g ∈ alignedRows 1 (quarticSlope e) :=
    h.small_align (V.sub_mem hf.mem hg.mem) ((hf.difference hg h).trans_eq (by decide))
  have hh := h.column (by decide : 8 ∈ eightPivots)
  have h₁ := aligned_mul (i := 1) (j := 1) (by decide) (by decide) (hl hp hh) (hl hq hh)
  have h₂ := aligned_mul (i := 1) (j := 1) (by decide) (by decide) (hl hu hh) (hl hv' hh)
  refine ⟨_,(alignedRows 1 _).add_mem (hl hp hu) (hl hq hv'),?_⟩
  rw [he,add_assoc,add_sub_cancel_left]
  exact (alignedRows 2 _).add_mem ((alignedRows 2 _).sub_mem h₁ h₂) (h.align8 hv hm hd)

theorem GateRows.twelve_gap (h : GateRows V eightPivots e)
    (hv : Program initial n V) (hp : SameRow V 8 p) (hq : SameRow V 8 q) :
    ∃ L ∈ alignedRows 1 (quarticSlope e), L.coeff 0 = 0 ∧
      reducedColumn eightPivots e (p*q) - e 8*L ∈ alignedRows 2 (quarticSlope e) := by
  obtain ⟨B,hB,hL⟩ := h.repeated_sixteen hv hp hq
  let R := rowRemainder eightPivots e (p*q)
  let a := (R.coeff R.natDegree)⁻¹
  let c := (C a*B).coeff 0
  refine ⟨C a*B-C c,(alignedRows 1 _).sub_mem (mul_C_mem a hB) (low_aligned_const c _),
    by rw [coeff_sub,coeff_C_zero,sub_self],?_⟩
  change C a*R-e 8*(C a*B-C c) ∈ _
  convert (alignedRows 2 _).add_mem (mul_C_mem a hL) (mul_C_mem c (h.octic_align hv)) using 1
  unfold R
  ring

theorem GateRows.third_octic (h : GateRows V fourPivots e)
    (hp : SameRow V 4 p) (hq : SameRow V 4 q) :
    reducedColumn fourPivots e (p*q) ∈ alignedRows 2 (quarticSlope e) := by
  have hl {x : ℝ[X]} (hx : x ∈ V) (hd : x.natDegree ≤ 4) :=
    h.align4 (by decide) (by decide) hx hd
  have ht := aligned_mul (i := 1) (j := 1) (by decide) (by decide)
    (hl hp.mem hp.degree.le) (hl hq.mem hq.degree.le)
  have hb : PencilSelection.bounded V 4 := h.bounded (by decide)
  have hi := hl (h.proj_mem (p*q)) (hb _ (h.proj_mem (p*q)))
  exact mul_C_mem _ ((alignedRows 2 _).sub_mem ht (aligned_mono (by decide : 1 < 2) hi))

end
end StructureCompetition.PencilSelection
