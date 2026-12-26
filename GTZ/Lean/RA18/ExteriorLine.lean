module

public import RA18.SparseIndexTwo
public import RA18.TripleTests
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! In rank three two complementary tight triples must each have a
single null line. This uses positivity on one common plane. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

variable {C : Matrix ι (Fin 3) ℝ} {I : Finset ι}

theorem plane_kernel (hi : Wins C w I) (hp : Index.Two (gap C w I))
    {z : Fin 3 → ℝ} (hz : z ≠ 0) (he : gap C w I z = 0)
    (u : Fin 3 → ℝ) (hu : gap C w I u = 0) : ∃ t : ℝ, u = t • z := by
  obtain ⟨x,y,h⟩ := hp
  let M : Frame 3 3 := Matrix.of ![x,y,z]
  have hc (v : Fin 3 → ℝ) :
      Mᵀ *ᵥ v = v 0 • x + v 1 • y + v 2 • z := by
    rw [mulVec_transpose,vecMul_eq_sum]
    simp [Fin.sum_univ_succ,M,add_assoc]
    rfl
  have hd (v : Fin 3 → ℝ) (hv : gap C w I (Mᵀ *ᵥ v) = 0) :
      v 0 = 0 ∧ v 1 = 0 := by
    rw [hc,gap_translate (fun a => sub_nonneg.mpr (hi a)) he] at hv
    by_contra! hn
    have ha : v 0 ≠ 0 ∨ v 1 ≠ 0 := or_iff_not_imp_left.mpr (fun h₀ => hn (not_not.mp h₀))
    exact (h _ _ ha).ne' hv
  have hf : Function.Injective Mᵀ.mulVec := by
    intro a b hab
    have hq : Mᵀ *ᵥ (a-b) = 0 := by rw [mulVec_sub,hab,sub_self]
    obtain ⟨h₀,h₁⟩ := hd (a-b) (by rw [hq,gap_zero])
    rw [hc,h₀,h₁,zero_smul,zero_smul,zero_add,zero_add] at hq
    have h₂ := (smul_eq_zero.mp hq).resolve_right hz
    apply sub_eq_zero.mp
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hf) u
  change Mᵀ *ᵥ v = u at hv
  obtain ⟨h₀,h₁⟩ := hd v (by rwa [hv])
  exact ⟨v 2,by rw [← hv,hc,h₀,h₁,zero_smul,zero_smul,zero_add,zero_add]⟩


theorem complement_line [DecidableEq ι] (hm : Minimum C w)
    (ht : ∑ i, w i < 1) (hc : I.card = 3) (hi : Wins C w I)
    (hj : Wins C w Iᶜ) (hjc : Iᶜ.card = 3) :
    ∃ i, Effective C w Iᶜ i := by
  have hp : Index.Two (gap C w Iᶜ) := hm.exterior_two ht hc hi
  obtain ⟨z,hz,hg⟩ := hm.lost Iᶜ hjc
  have he := le_antisymm hg (sub_nonneg.mpr (hj z))
  have hs : ∃ i ∈ Iᶜ, (C *ᵥ z) i ≠ 0 := by
    by_contra! h
    rw [gap,sum_eq_zero (fun i hi => by rw [h i hi];norm_num),zero_sub] at he
    exact (neg_neg_of_pos (cost_pos hm.full hm.pos hz)).ne he
  obtain ⟨i,hj',hv⟩ := hs
  refine ⟨i,hjc,hj',fun x => sub_nonneg.mpr (hj x),⟨z,hz,he⟩,?_⟩
  intro x hx hk
  obtain ⟨t,rfl⟩ := plane_kernel hj hp hz he x hk
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (fun h => hx (by rw [h,zero_smul])) hv

theorem both_lines {C : Frame 6 3} {w : Fin 6 → ℝ} {I : Finset (Fin 6)}
    (hm : Minimum C w) (ht : ∑ i, w i < 1)
    (hc : I.card = 3) (hi : Wins C w I) (hj : Wins C w Iᶜ) :
    (∃ i, Effective C w I i) ∧ (∃ i, Effective C w Iᶜ i) := by
  have hJ : Iᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,hc]
  refine ⟨?_,complement_line hm ht hc hi hj hJ⟩
  simpa using complement_line hm ht hJ hj (by simpa using hi) (by simpa using hc)

theorem obstruction_iff_planes :
    ¬ Original ↔ ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ),
      3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Extremal A w ∧ (∀ i, sq (A i) = 1) ∧
        ∀ I : Finset (Fin n), I.card = r → Wins A w I → Index.Two (gap A w Iᶜ) := by
  constructor
  · intro h
    obtain ⟨r,n,A,w,hr,hl,hu,he,hs⟩ := failure_iff_unit_rows.mp h
    exact ⟨r,n,A,w,hr,hl,hu,he,hs,fun _ => he.minimum.exterior_two he.budget⟩
  rintro ⟨_,_,_,_,_,_,_,he,_⟩
  exact he.failure

end RA18.Weight
