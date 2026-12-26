module

public import RankCompetition.TR05.FanStar

/-!
In an affine monomial chart the second derivative at zero has
support in weight two. The same bound holds in the triangular basis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
open Chart
variable (C : Chart K Q)

theorem vo (q : Q) (v : Q) :
    point C q v = if C.mask v ⊆ C.mask q then 1 else 0 := by
  simp [point,Chart.val,Chart.m,lift,prod_ite_zero,subset_iff]

theorem dd_out (x y : K → ℝ) (q : Q) (h : 2 < (C.mask q).card) :
    C.hess 0 x y q = 0 := by
  unfold Chart.hess Chart.dd
  apply sum_eq_zero
  intro i hi
  rw [Chart.d_zero (by rw [card_erase_of_mem hi];omega),mul_zero]

theorem low [Fintype Q] (T : (Q → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ q, (C.mask q).card ≤ 2 → T (point C q) = 0)
    (q : Q) (hq : (C.mask q).card ≤ 2) : T (delta q) = 0 := by
  induction q using WellFounded.induction (measure (fun q => (C.mask q).card)).wf with
  | h q ih =>
    let s := univ.filter (fun r => C.mask r ⊆ C.mask q)
    have he : point C q = ∑ r ∈ s, delta r := by
      ext k
      simp [s,vo,delta,Finset.sum_apply,Pi.single_apply]
    have hx := h q hq
    rw [he,map_sum] at hx
    rw [← hx]
    symm
    apply sum_eq_single_of_mem q (by simp [s])
    intro r hr hn
    have hl := card_lt_card (ssubset_of_subset_of_ne (mem_filter.mp hr).2 (C.inj.ne hn))
    exact ih r hl (hl.le.trans hq)

theorem kill_hess [Fintype Q] (T : (Q → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ q, (C.mask q).card ≤ 2 → T (point C q) = 0)
    (x y : K → ℝ) : T (C.hess 0 x y) = 0 := by
  rw [unpack (C.hess 0 x y),map_sum]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : (C.mask i).card ≤ 2
  · rw [map_smul,low C T h i hi,smul_zero]
  rw [dd_out C x y i (by omega),zero_smul,map_zero]

theorem origin_ray (i : K) :
    C.der 0 (delta i) = point C (C.site i) - point C C.pivot := by
  funext q
  have he := C.empty
  by_cases h : q = C.pivot
  · subst q
    simp [vo,C.empty]
  by_cases hi : q = C.site i
  · subst q
    simp [vo,C.single,C.empty,delta]
  have hn : ¬C.mask q ⊆ C.mask (C.site i) := by
    rw [C.single]
    intro hs
    have ht : C.mask q ≠ ∅ := fun a => h (C.inj (a.trans he.symm))
    have h₁ := card_pos.mpr (ne_empty_iff_nonempty.mp ht)
    have ha := eq_of_subset_of_card_le hs (by rw [card_singleton];omega)
    exact hi (C.inj (ha.trans (C.single _).symm))
  have hp : ¬C.mask q ⊆ C.mask C.pivot := fun hs => hn (hs.trans (by simp [C.empty]))
  rw [Pi.sub_apply,vo,vo,ite_eq_right hn,ite_eq_right hp,sub_zero]
  by_cases hs : 2 ≤ (C.mask q).card
  · exact Chart.d_zero hs _
  have hc : (C.mask q).card ≠ 0 := fun hc =>
    h (C.inj ((card_eq_zero.mp hc).trans C.empty.symm))
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (C.mask q).card = 1 by omega)
  have hne : j ≠ i := by
    rintro rfl
    exact hi (C.inj (hj.trans (C.single _).symm))
  rw [C.inj (hj.trans (C.single _).symm),C.der_site,off_delta hne]

end Vertices

end RankCompetition.TR05.Fan
