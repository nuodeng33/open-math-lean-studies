module

public import RA18.UnitPair
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A perturbation annihilating the chosen scalar readings
also annihilates each entire null vector via polarization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open scoped Classical

theorem polar_cost (A : Matrix ι (Fin r) ℝ) (v : ι → ℝ) (x y : Fin r → ℝ) :
    cost A v (y+x) = cost A v y + cost A v x + 2 * (x ⬝ᵥ ((Aᵀ * diagonal v * A) *ᵥ y)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]
  unfold cost dotProduct
  simp only [Pi.add_apply,mulVec_add,mulVec_diagonal,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem drift_translate {v : ι → ℝ} {S : Finset ι} (h₀ : Wins A w S)
    {t : ℝ} (ht : 0 < t) (h₁ : Wins A (drift w v t) S)
    {x : Fin r → ℝ} (hx : gap A w S x = 0) (hv : cost A v x = 0) (y : Fin r → ℝ) :
    x ⬝ᵥ ((Aᵀ * diagonal v * A) *ᵥ y) = 0 := by
  have h₂ : gap A (drift w v t) S x = 0 := by rw [drift_eq,hx,hv,mul_zero,sub_zero]
  have h₃ := gap_translate (fun z => sub_nonneg.mpr (h₀ z)) hx y 1
  have h₄ := gap_translate (fun z => sub_nonneg.mpr (h₁ z)) h₂ y 1
  rw [one_smul] at h₃
  rw [one_smul,drift_eq,drift_eq,h₃,polar_cost,hv] at h₄
  apply mul_left_cancel₀ ht.ne'
  linarith only [h₄]

theorem Minimum.no_drift (hm : Minimum A w) (hr : 1 ≤ r)
    (hi : LinearIndependent ℝ (moment A))
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hker : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) (v : ι → ℝ)
    (ht : ∑ i, v i ≤ 0) (hp : ∀ S, 0 ≤ cost A v (z S)) :
    v = 0 := by
  obtain ⟨_,t,ht',hm',hw⟩ := hm.move_support z hker v ht hp
  have hah : Nonempty ι := Fintype.card_pos_iff.mp <| by
    have hhi := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) hm.full
    rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_pi] at hhi
    exact hr.trans hhi
  obtain ⟨i⟩ := hah
  have hz (y : Fin r → ℝ) : (Aᵀ * diagonal v * A) *ᵥ y = 0 := by
    by_contra hn
    obtain ⟨T,hT,hv⟩ := contact_spans hm' i hn
    have hc : T ∈ tightSets A (drift w v t) :=
      mem_tight.mpr ⟨hT.card,fun x => sub_nonneg.mp (hT.psd x)⟩
    let S : ↥(tightSets A w) := ⟨T,hw hc⟩
    have hq := hT.psd (z S)
    have hx : gap A w T (z S) = 0 := (hker S).2
    rw [drift_eq,hx] at hq
    have he := le_antisymm (le_of_mul_le_mul_left (by linarith only [hq]) ht') (hp S)
    apply hv (z S) (hker S).1
    · rw [drift_eq,hx,he,mul_zero,sub_zero]
    rw [dotProduct_comm]
    exact drift_translate (mem_tight.mp S.property).2 ht' (mem_tight.mp hc).2 hx he y
  rw [Fintype.linearIndependent_iff] at hi
  apply funext
  exact hi v ((moment_zero_iff A v).mpr (Matrix.ext_of_mulVec_single fun i => by
    rw [hz,Matrix.zero_mulVec]))

end RA18.Weight
