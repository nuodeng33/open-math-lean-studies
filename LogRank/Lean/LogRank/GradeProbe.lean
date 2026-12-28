module

public import LogRank.GradeExtension

/-! The two unequal dilations give a contraction with the same probe budget in every physical degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

theorem base_charge (hw : RangeOK w G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (hS : 0 < S) (v : Key (W Z d) d → ℝ) (p : Key Z d) :
    let u := E₀ (next w G) G (enlarge w G z γ β R S) x *ᵥ v
    test (base w G z x γ β (transfer w G z γ β R S x)) (tens ((R x).col p) v) ≤
      test (damp Z d β) (charge γ S (low (next w G) G u) p) := by
  intro u
  have hg : 0 < γ := zero_lt_one.trans_le hγ
  have hb : 0 < β := by rw [hβ]; positivity
  have hu : u ∈ broad (next w G) G (enlarge w G z γ β R S) x := E₀_mem ..
  have he := charge_broad w G (β • z) _ x hw hS hg.ne' (probes_pos w G z γ β R) p hu
  have hm := damp_broad w G z x hb.ne' he
  rw [mulVec_sub] at hm
  rw [test,base_tens,transfer_read]
  change let t := damp Z d β *ᵥ mix (damp Z d γ *ᵥ (probes w G z γ β R x).col p)
                    ((J Z d)ᵀ *ᵥ u)
         (t - E₀ w G z x *ᵥ t) ⬝ᵥ (t - E₀ w G z x *ᵥ t) ≤ _
  dsimp only
  rw [residual w G z x hm]
  exact proj_residual (E₀_symm ..) (E₀_idem ..) _

theorem base_probe (hw : RangeOK w G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (hS : 0 < S) (v : Key (W Z d) d → ℝ) :
    probe (base w G z x γ β (transfer w G z γ β R S x)) (R x) v ≤ (S^2)⁻¹ * (v ⬝ᵥ v) := by
  apply (sum_le_sum (s := univ) fun p _ => base_charge w G z γ β R S x hw hγ hβ hS v p).trans
  apply (charge_bound hγ hβ S _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (low_short _ _ _).trans (E₀_short _ _ _ _ v)

theorem block_probe [Fintype I] (hw : RangeOK w G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (hS : 0 < S) (v : Key (W Z d) d × I → ℝ) (hv : v ⬝ᵥ v = 1) :
    probe (advBlock (base w G z x γ β (transfer w G z γ β R S x)) I) (R x) v ≤
      (S^2)⁻¹ := by
  apply (adv_block_probe_le _ _ (base_probe w G z γ β R S x hw hγ hβ hS) v).trans_eq
  rw [hv,mul_one]

end LogRank.Grade
