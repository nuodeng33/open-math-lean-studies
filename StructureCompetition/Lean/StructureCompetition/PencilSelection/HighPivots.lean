module

public import StructureCompetition.PencilSelection.HighStrip

/-!
# Two common high pivots and exclusion of the smaller third peak

PAIR-OBSTRUCTION.md §1. The minor on rows 24 and 20 excludes
all repeated-twelve patterns with a third maximum below eight.
Removing row 24 then removes rows 21, 22 and 23 as well.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {n : ℕ} {p q t : ℝ[X]}

theorem small_strip_minor (hn : n < 20)
    (hp : p ∈ highStrip n t) (hq : q ∈ highStrip n t) : headMinor p q = 0 := by
  obtain ⟨x,hx,a,rfl⟩ := mem_augment.mp hp
  obtain ⟨y,hy,b,rfl⟩ := mem_augment.mp hq
  have hd := (below_iff.mp hx).trans_lt hn
  have he := (below_iff.mp hy).trans_lt hn
  rw [headMinor,smul_eq_C_mul,smul_eq_C_mul,coeff_add,coeff_add,coeff_add,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt hd,coeff_eq_zero_of_natDegree_lt he,
    coeff_eq_zero_of_natDegree_lt (hd.trans (by decide : 20 < 24)),
    coeff_eq_zero_of_natDegree_lt (he.trans (by decide : 20 < 24))]
  ring

theorem SixPair.third_eight (A : SixPair V) (ht : A.prefixData.T.height = 12) :
    A.prefixData.H.height = 8 := by
  have h := A.prefixData.pattern
  by_contra h₀
  have h₁ := A.fifth_shape
  have h₂ : A.fifth.natDegree = 24 := by
    rcases h₁ with ⟨_,h⟩|h
    · unfold FastFour.twenty at h
      omega
    exact h.1
  have hd := A.dependence.resolve_right (fun hs => by have := hs.1; omega)
  exact A.independent (small_strip_minor (by omega)
    (A.prefixData.T.strip_square A.a A.b) (A.prefixData.T.strip_square hd.1 hd.2))

theorem SixPair.fourth_ten (A : SixPair V) (ht : A.prefixData.T.height = 10) :
    A.serial := by
  rcases A.dependence with hd|hs
  · obtain ⟨_,_,hle⟩ := A.high
    have ha := A.sums.1
    have hb := A.sums.2
    have h₁ := A.prefixData.T.bound _ A.a
    have h₂ := A.prefixData.T.bound _ A.b
    have h₃ := A.prefixData.T.bound _ hd.1
    have h₄ := A.prefixData.T.bound _ hd.2
    omega
  exact hs

theorem SixPair.strip (A : SixPair V) :
    ∃ t : ℝ[X], t.natDegree = 24 ∧ A.output ≤ highStrip 20 t := by
  have hv : V ≤ belowRow 20 := below_subset (bounded_mono A.prefixData.bound (by decide))
  have hv' (t : ℝ[X]) : V ≤ highStrip 20 t := hv.trans le_sup_left
  have fh := A.fifth_shape.imp And.left And.left
  have sh : A.sixth.natDegree = 20 ∨ A.sixth.natDegree = 24 := by
    rcases A.dependence with h|h
    · exact (A.direct_shape h).imp And.left And.left
    exact Or.inr h.2.1
  have hl := A.high.2.2
  rcases fh with hf|hf
  · exact ⟨A.sixth,by omega,pair_span_le (hv' _) (old_mem (below_iff.mpr hf.le)) (new_mem _ _)⟩
  rcases sh with hs|hs
  · exact ⟨A.fifth,hf,pair_span_le (hv' _) (new_mem _ _) (old_mem (below_iff.mpr hs.le))⟩
  have hd := A.dependence.resolve_right (fun h => by have := h.1; omega)
  have h := A.prefixData.pattern
  rcases h.2.2.2.1 with ht|ht|ht
  · exact False.elim (by have := (A.fourth_ten ht).1; omega)
  · have he : A.prefixData.T.gen.natDegree = 12 := ht
    have hu : A.prefixData.T.height + A.prefixData.H.height ≤ 20 := by omega
    refine ⟨A.prefixData.T.gen*A.prefixData.T.gen,?_,pair_span_le (hv' _)
      (highStrip_le hu (A.prefixData.T.strip_square A.a A.b))
      (highStrip_le hu (A.prefixData.T.strip_square hd.1 hd.2))⟩
    have hn : A.prefixData.T.gen ≠ 0 := by intro hz; simp [hz] at he
    rw [natDegree_mul hn hn,he]
  have he : A.prefixData.T.gen.natDegree = 16 := ht
  have hk : A.prefixData.H.gen.natDegree = 8 := h.2.2.2.2 ht
  refine ⟨A.prefixData.T.gen*A.prefixData.H.gen,?_,pair_span_le (hv' _)
    (A.prefixData.sixteen_shape ht A.a A.b hf)
    (A.prefixData.sixteen_shape ht hd.1 hd.2 hs)⟩
  have hn : A.prefixData.T.gen ≠ 0 := by intro hz; simp [hz] at he
  have hm : A.prefixData.H.gen ≠ 0 := by intro hz; simp [hz] at hk
  rw [natDegree_mul hn hm,he,hk]

end
end StructureCompetition.PencilSelection
