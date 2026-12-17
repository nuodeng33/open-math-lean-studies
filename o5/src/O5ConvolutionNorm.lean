module

public import O5CharacterConvolution
public import O5Conjugate

@[expose] public section

/-! A direct norm bound for actual character convolution, without a choice
of matrix coefficient basis. The normalized kernel is self-adjoint and
a positive scalar times an orthogonal projection. -/
open Finset CategoryTheory
open scoped InnerProductSpace
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

abbrev Signal (G : Type) [Fintype G] := EuclideanSpace ℂ G

def convolve (χ : G → ℂ) (u : Signal G) : Signal G :=
  WithLp.toLp 2 fun g => (Fintype.card G : ℂ)⁻¹ * ∑ h, χ (g*h⁻¹) * u h

@[simp] theorem convolve_apply (χ : G → ℂ) (u : Signal G) (g : G) :
    convolve χ u g = (Fintype.card G : ℂ)⁻¹ * ∑ h, χ (g*h⁻¹) * u h := rfl

theorem kernel_square (V : FDRep ℂ G) [Simple V] (g h : G) :
    (∑ c, V.character (g*c⁻¹) * V.character (c*h⁻¹)) =
      (Fintype.card G : ℂ)/(Module.finrank ℂ V : ℂ) * V.character (g*h⁻¹) := by
  refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun c => ?_).trans
    (character_convolution_square V (g*h⁻¹))
  change V.character (g*c⁻¹) * V.character (c*h⁻¹) =
    V.character (g*h⁻¹*(c*h⁻¹)⁻¹) * V.character (c*h⁻¹)
  have he : g*c⁻¹ = g*h⁻¹*(c*h⁻¹)⁻¹ := by group
  rw [he]

theorem convolve_square (V : FDRep ℂ G) [Simple V] (u : Signal G) :
    convolve V.character (convolve V.character u) =
      (Module.finrank ℂ V : ℂ)⁻¹ • convolve V.character u := by
  apply WithLp.ofLp_injective
  funext g
  let q : ℂ := (Fintype.card G : ℂ)⁻¹
  let d : ℂ := (Module.finrank ℂ V : ℂ)⁻¹
  have H : (∑ c, V.character (g*c⁻¹) * (q * ∑ h, V.character (c*h⁻¹) * u h)) =
      d * ∑ h, V.character (g*h⁻¹) * u h := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have ht (h : G) :
        (∑ c, V.character (g*c⁻¹) * (q * (V.character (c*h⁻¹) * u h))) =
          d*(V.character (g*h⁻¹) * u h) := by
      have hp : q * ((Fintype.card G : ℂ)/(Module.finrank ℂ V : ℂ)) = d := by
        have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        change (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ)/(Module.finrank ℂ V : ℂ)) = d
        rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      calc
        _ = q * ((∑ c, V.character (g*c⁻¹) * V.character (c*h⁻¹)) * u h) := by
          rw [Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
        _ = _ := by
          rw [kernel_square,mul_assoc (((Fintype.card G:ℂ))/(Module.finrank ℂ V:ℂ)),← mul_assoc q,hp]
    simp only [ht]
  change q * (∑ c, V.character (g*c⁻¹) * (q * ∑ h, V.character (c*h⁻¹) * u h)) =
    d * (q * ∑ h, V.character (g*h⁻¹) * u h)
  rw [H]
  ring

theorem convolve_selfadj (V : FDRep ℂ G) (u v : Signal G) :
    ⟪convolve V.character u, v⟫_ℂ = ⟪u, convolve V.character v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply', convolve_apply, ← Complex.star_def,star_mul,star_sum,star_inv₀,star_natCast]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  have hm : star (V.character (g*h⁻¹)) = V.character (h*g⁻¹) := by
    rw [← character_inv_eq_star,mul_inv_rev,inv_inv]
  rw [hm]
  ring

set_option maxHeartbeats 800000 in
theorem convolve_norm_le (V : FDRep ℂ G) [Simple V] (u : Signal G) :
    ‖convolve V.character u‖ ≤ (Module.finrank ℂ V : ℝ)⁻¹ * ‖u‖ := by
  let v := convolve V.character u
  let d := (Module.finrank ℂ V : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (simple_rank_pos V)
  have h : ‖v‖ ^ 2 ≤ d⁻¹ * ‖u‖ * ‖v‖ := calc
    _ = ‖⟪v,v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
    _ = d⁻¹ * ‖⟪u,v⟫_ℂ‖ := by
      have ha : ⟪v,v⟫_ℂ = ⟪u,convolve V.character v⟫_ℂ := convolve_selfadj V u v
      have hs : convolve V.character v = (Module.finrank ℂ V:ℂ)⁻¹ • v := convolve_square V u
      rw [ha,hs,inner_smul_right,norm_mul,norm_inv,Complex.norm_natCast]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_inner_le_norm u v) (by positivity)
  by_cases hn : ‖v‖ = 0
  · rw [show ‖convolve V.character u‖ = ‖v‖ from rfl,hn]
    positivity
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    rw [pow_two] at h
    have h' : ‖v‖ ≤ d⁻¹ * ‖u‖ := (mul_le_mul_iff_left₀ hp).mp h
    exact h'

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.convolve_norm_le
