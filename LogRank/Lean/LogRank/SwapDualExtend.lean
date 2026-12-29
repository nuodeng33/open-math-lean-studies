module

public import LogRank.SwapBasisProtocol
public import Mathlib.Analysis.Convex.Cone.Extension
public import LogRank.PolarTest

/-! Extend a scalar test on a range without increasing its trace norm bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J]

theorem nuc_zero : nuclear (0 : Matrix I J ℝ) = 0 := by
  obtain ⟨U,_,h⟩ := polar_test_exists (0 : Matrix I J ℝ)
  simpa using h.symm

theorem nuc_pos_smul (M : Matrix I J ℝ) {c : ℝ} (hc : 0 < c) :
    nuclear (c • M) = c * nuclear M := by
  apply le_antisymm (nuclear_smul M hc.le)
  have hm := nuclear_smul (c • M) (inv_nonneg.mpr hc.le)
  rw [inv_smul_smul₀ hc.ne',← div_eq_inv_mul,le_div_iff₀ hc,mul_comm] at hm
  exact hm

theorem extend_nuclear {E : Type} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] Matrix I J ℝ) (F : E →ₗ[ℝ] ℝ) (hs : 0 ≤ s)
    (h : ∀ v, F v ≤ s * nuclear (T v)) :
    ∃ L : Matrix I J ℝ →ₗ[ℝ] ℝ, (∀ v, L (T v) = F v) ∧
      ∀ M, L M ≤ s * nuclear M := by
  have hz (v : E) (hv : T v = 0) : F v ≤ 0 := by simpa [hv,nuc_zero] using h v
  have eq (u v : E) (he : T u = T v) : F u = F v := by
    apply le_antisymm
    · simpa using hz (u-v) (by rw [map_sub,he,sub_self])
    · simpa using hz (v-u) (by rw [map_sub,he,sub_self])
  obtain ⟨j,hj⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (M : LinearMap.range T) : T (j M) = (M : Matrix I J ℝ) :=
    congrArg Subtype.val (LinearMap.congr_fun hj M)
  have hf (M : LinearMap.range T) : (F.comp j) M ≤ s * nuclear (M : Matrix I J ℝ) := by
    simpa only [LinearMap.comp_apply,he] using h (j M)
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear
    ⟨LinearMap.range T, F.comp j⟩ (fun M => s * nuclear M)
    (fun c hc M => by rw [nuc_pos_smul M hc]; ring)
    (fun M N => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (nuclear_add M N) hs)
    hf
  refine ⟨L,fun v => ?_,hb⟩
  exact (hL (T.rangeRestrict v)).trans (eq _ _ (he _))

end LogRank.SwapDual
