module

public import RA18.Model
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith

/-! A positive combination can be reduced to independent generators
without increasing the sum of its coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Finset
variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

private theorem dependency {a : ι → E} {S : Finset ι}
    (hd : ¬ LinearIndepOn ℝ a S) :
    ∃ c : ι → ℝ, (∑ i ∈ S, c i • a i) = 0 ∧ 0 ≤ ∑ i ∈ S, c i ∧ ∃ j ∈ S, 0 < c j := by
  obtain ⟨f,hf,j,hj,hj'⟩ := not_linearIndepOn_finset_iff.mp hd
  have orient : ∃ c : ι → ℝ, (∑ i ∈ S, c i • a i) = 0 ∧
      0 ≤ ∑ i ∈ S, c i ∧ c j ≠ 0 := by
    rcases le_total 0 (∑ i ∈ S, f i) with h|h
    · exact ⟨f,hf,h,hj'⟩
    refine ⟨fun i => -f i,?_,?_,neg_ne_zero.mpr hj'⟩
    · simp [neg_smul,sum_neg_distrib,hf]
    rw [sum_neg_distrib]
    exact neg_nonneg.mpr h
  obtain ⟨c,hc,hs,hn⟩ := orient
  refine ⟨c,hc,hs,?_⟩
  by_contra! hz
  have he : ∑ i ∈ S, c i < ∑ _i ∈ S, (0:ℝ) :=
    sum_lt_sum hz ⟨j,hj,lt_of_le_of_ne (hz j hj) hn⟩
  rw [sum_const_zero] at he
  exact he.not_ge hs

private theorem reduce_once (a : ι → E) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hd : ¬ LinearIndepOn ℝ a S) :
    ∃ (T : Finset ι) (v : ι → ℝ), T ⊂ S ∧ (∀ i ∈ T, 0 < v i) ∧
      (∑ i ∈ T, v i) ≤ ∑ i ∈ S, w i ∧
      (∑ i ∈ T, v i • a i) = ∑ i ∈ S, w i • a i := by
  classical
  obtain ⟨c,hc,hs,j,hj,hp⟩ := dependency hd
  let U := S.filter fun i => 0 < c i
  obtain ⟨k,hk,hmin⟩ := exists_min_image U (fun i => w i / c i) ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩
  obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
  let t := w k/c k
  have ht : 0 < t := div_pos (hw k hk₁) hk₂
  let v := fun i => w i - t*c i
  have hv (i) (hi : i ∈ S) : 0 ≤ v i := by
    apply sub_nonneg.mpr
    rcases le_or_gt (c i) 0 with hu|hu
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hu).trans (hw i hi).le
    exact (le_div_iff₀ hu).mp (hmin i (mem_filter.mpr ⟨hi,hu⟩))
  let T := S.filter fun i => 0 < v i
  have hk' : v k = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hk₂.ne').symm
  have hz (i) (hi : i ∈ S) (hn : i ∉ T) : v i = 0 :=
    le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (hv i hi)
  have hsub : T ⊆ S := filter_subset _ _
  refine ⟨T,v,⟨hsub,fun h => (lt_irrefl (0:ℝ)) (by
    simpa only [hk'] using (mem_filter.mp (h hk₁)).2)⟩,
    fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · rw [sum_subset hsub hz]
    unfold v
    rw [sum_sub_distrib,← mul_sum]
    exact sub_le_self _ (mul_nonneg ht.le hs)
  rw [sum_subset hsub (fun i hi hn => by rw [hz i hi hn,zero_smul])]
  simp only [v,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hc,smul_zero,sub_zero]

theorem independent_support (a : ι → E) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    ∃ (T : Finset ι) (v : ι → ℝ), T ⊆ S ∧ (∀ i ∈ T, 0 < v i) ∧
      (∑ i ∈ T, v i) ≤ ∑ i ∈ S, w i ∧
      (∑ i ∈ T, v i • a i) = (∑ i ∈ S, w i • a i) ∧ LinearIndepOn ℝ a T := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hd : LinearIndepOn ℝ a S
    · exact ⟨S,w,Subset.rfl,hw,le_rfl,rfl,hd⟩
    obtain ⟨U,u,hu,hp,hs,he⟩ := reduce_once a S w hw hd
    obtain ⟨T,v,ht,hv,hv',he',hl⟩ := ih U hu u hp
    exact ⟨T,v,ht.trans hu.1,hv,hv'.trans hs,he'.trans he,hl⟩

end RA18.Weight
