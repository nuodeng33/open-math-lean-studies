module

public import RA18.ContactAlternative
public import RA18.SparseSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite common-weight alternative with as many price coordinates as support slots. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset
open scoped Classical


variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A price can concentrate arbitrarily close to any coordinate. A winning
law balances every coordinate using the same probabilities. -/
def Paid (M : Matrix κ ι ℝ) : Prop :=
  ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
    ∃ S, (M *ᵥ w) S ≤ 0

theorem distribution [Nonempty ι] (M : Matrix κ ι ℝ) (h : Paid M) :
    ∃ p : κ → ℝ, (∀ S, 0 ≤ p S) ∧ 0 < ∑ S, p S ∧
      ∀ i, ∑ S, p S * M S i ≤ 0 := by
  let N : Matrix (κ ⊕ ι) ι ℝ := Matrix.of
    (Sum.elim (fun S => M S) (fun i => Pi.single i (1 : ℝ)))
  have hN (v : ι → ℝ) (hv : ∀ j, 0 < (N *ᵥ v) j) : False := by
    have hp (i) : 0 < v i := by
      simpa [N,mulVec,dotProduct,Pi.single_apply] using hv (.inr i)
    have ht := sum_pos (s := univ) (fun i _ => hp i) univ_nonempty
    let w := (∑ i, v i)⁻¹ • v
    obtain ⟨S,hS⟩ := h w (fun i => mul_pos (inv_pos.mpr ht) (hp i)) (by
      simp only [w,Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ ht.ne'])
    have hz : 0 < (M *ᵥ v) S := hv (.inl S)
    rw [show w = (∑ i, v i)⁻¹ • v from rfl,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hS
    exact (mul_pos (inv_pos.mpr ht) hz).not_ge hS
  obtain ⟨q,hq,h1,hz⟩ := nonneg_price N hN
  let p (S) := q (.inl S)
  have he (i) : (∑ S, p S * M S i) + q (.inr i) = 0 := by
    have hh := hz i
    rw [Fintype.sum_sum_type] at hh
    simpa [p,N,Pi.single_apply] using hh
  have hp (S) : 0 ≤ p S := hq _
  refine ⟨p,hp,?_,fun i => by linarith only [he i,hq (.inr i)]⟩
  by_contra! hle
  have hp0 : ∀ S, p S = 0 := fun S => le_antisymm
    ((single_le_sum (fun j (_ : j ∈ univ) => hp j) (mem_univ S)).trans hle) (hp S)
  have hq0 (i) : q (.inr i) = 0 := by simpa [hp0] using he i
  rw [Fintype.sum_sum_type] at h1
  change (∑ S, p S) + _ = _ at h1
  simp [hp0,hq0] at h1

theorem thin [Nonempty ι] (M : Matrix κ ι ℝ) (h : Paid M) :
    ∃ (T : Finset κ) (p : κ → ℝ), T.Nonempty ∧ T.card ≤ Fintype.card ι ∧
      (∀ S ∈ T, 0 < p S) ∧ ∀ i, ∑ S ∈ T, p S * M S i ≤ 0 := by
  obtain ⟨q,hq,hq1,hq2⟩ := distribution M h
  let a (S : κ) (i : ι) := 1 - M S i
  let P := univ.filter (fun S => 0 < q S)
  obtain ⟨T,p,_,hp,hs,he,hl⟩ :=
    independent_support a P q (fun _ hS => (mem_filter.mp hS).2)
  have hn : (∑ S ∈ P, q S) = ∑ S, q S := by
    refine sum_subset (subset_univ _) (fun S hS hnot => le_antisymm ?_ (hq S))
    exact not_lt.mp fun hi => hnot (mem_filter.mpr ⟨hS,hi⟩)
  rw [hn] at hs
  have full (i : ι) : (∑ S ∈ P, q S * M S i) = ∑ S, q S * M S i := by
    refine sum_subset (subset_univ _) (fun S hS hnot => ?_)
    have hh : q S = 0 := le_antisymm
      (not_lt.mp fun hi => hnot (mem_filter.mpr ⟨hS,hi⟩)) (hq S)
    rw [hh,zero_mul]
  have hz (i : ι) : (∑ S, q S) ≤ (∑ S ∈ T, p S) - ∑ S ∈ T, p S * M S i := by
    have ht := congrFun he i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,mul_sub,mul_one,
      sum_sub_distrib,hn,full] at ht
    rw [ht]
    linarith only [hq2 i]
  refine ⟨T,p,?_,?_,hp,fun i => by linarith only [hz i,hs]⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    by_contra hem
    have he' : T = ∅ := not_nonempty_iff_eq_empty.mp hem
    have hh := hz i
    simp only [he',sum_empty,sub_self] at hh
    exact hq1.not_ge hh
  have hh : Fintype.card T ≤ Module.finrank ℝ (ι → ℝ) := hl.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hh

end RA18.Weight.Mixture
