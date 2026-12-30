module

public import LogRank.HaloSource

/-! An exact initial common representation inside the column space. No row padding is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

open RankDesign

variable [Fintype X] [Fintype Y]
theorem seed [Nonempty Y] (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ E : Matrix X X ℝ, Joint f E (full X) ∧ (∀ i, E i i = (r:ℝ) + 1) ∧
      (∀ i, E.col i ∈ columns f) ∧ E.rank ≤ r + 1 := by
  obtain ⟨I,_,u,B,hI,H⟩ := BlockMoment.coordinates f hr
  obtain ⟨p,hp,hm,hd,hv⟩ := optimal H
  obtain ⟨R,hR,eR⟩ := Angle.root_exists hm
  let s := √((r:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s*s = (r:ℝ)+1 := Real.mul_self_sqrt (by positivity)
  let C := cov B p
  let V : Matrix X I ℝ := Matrix.of fun i => s • (R *ᵥ u i)
  let w (y : Y) := s⁻¹ • (R *ᵥ (C⁻¹ *ᵥ B y))
  have hpair (v z : I → ℝ) : (R *ᵥ v) ⬝ᵥ (R *ᵥ z) = v ⬝ᵥ (C *ᵥ z) := by
    unfold C
    rw [← eR, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, Angle.sym hR]
  have hinv (v : I → ℝ) : C *ᵥ (C⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'), one_mulVec]
  have hcard : (Fintype.card I : ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast hI.trans_le ((Paths.signed_rank f).trans (Nat.succ_le_succ hr))
  have hw (y : Y) : w y ⬝ᵥ w y ≤ 1 := by
    unfold w
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hpair, hinv,
      dotProduct_comm, ← mul_assoc, ← mul_inv, hs2, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hv y).trans hcard
  have hy (i : X) (y : Y) : V i ⬝ᵥ w y = Paths.signed f i y := by
    change (s • (R *ᵥ u i)) ⬝ᵥ (s⁻¹ • (R *ᵥ (C⁻¹ *ᵥ B y))) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hpair, hinv,
      mul_inv_cancel_left₀ hs.ne', dotProduct_comm, H.sign]
  have hE (i j : X) : (V * Vᵀ) i j =
      ((r:ℝ)+1) * ∑ y, p y * (Paths.signed f i y * Paths.signed f j y) := by
    change (s • (R *ᵥ u i)) ⬝ᵥ (s • (R *ᵥ u j)) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs2,
      hpair, show C = cov B p from rfl, cov_pair]
    simp_rw [dotProduct_comm (u i), H.sign i, H.sign j]
  have hc (j : X) : (V * Vᵀ).col j ∈ columns f := by
    have h : (V * Vᵀ).col j =
        ∑ y, (((r:ℝ)+1)*p y*Paths.signed f j y) • (fun i => Paths.signed f i y) := by
      ext i
      rw [col_apply,hE, Finset.mul_sum, Finset.sum_apply]
      apply sum_congr rfl
      intro y _
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨y,rfl⟩
  refine ⟨_,start V w hw hy,?_,hc,col_rank hc hr⟩
  intro i
  simp_rw [hE, ← sq, Angle.sign_square, mul_one, hp, mul_one]

end LogRank.Halo
