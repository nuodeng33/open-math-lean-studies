module

public import LogRank.JadeRay
public import LogRank.JadeInvert

/-! Use the empty suffix to read the tensor powers of the selected direction at unit preimage price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def spike (v : Coef Z d) : Op Z d := vecMulVec v (Jet.one Z d)

theorem spike_cost (hv : en v ≤ 1) : Contractive (spike v) := by
  intro x
  change en (spike v *ᵥ x) ≤ en x
  have he : spike v *ᵥ x = (Jet.one Z d ⬝ᵥ x) • v := by
    funext i
    simp only [spike,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,en_factor]
  apply (mul_le_of_le_one_right (sq_nonneg _) hv).trans
  have hs : (Jet.one Z d ⬝ᵥ x)^2 ≤ en (Jet.one Z d)*en x := Angle.cs _ _
  rwa [one_en,one_mul] at hs

theorem unit_factor (hz : v (empty Z d) = 0) :
    kernel v * spike (Jet.one Z d) = spike (up Z d *ᵥ v) := by
  have h : hankel v *ᵥ Jet.one Z d = v := by
    have h' : hankel v *ᵥ Jet.one Z d = clean v := by
      funext i
      simp only [mulVec,dotProduct,Jet.one,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
      by_cases hi : i = empty Z d
      · simp [hi,hankel_empty,clean_nil]
      simp [hankel,hi,mulVec,dotProduct,merge_right,ite_mul,clean,present]
    exact h'.trans (clean_of hz)
  rw [kernel,spike,spike,mul_vecMulVec,← mulVec_mulVec,up_one,← mulVec_mulVec,h]

theorem Input.spike_bound (a : Input m k L η ξ f P) (b : Target P η v)
    (hv : en (up Z d *ᵥ v) ≤ 1) (hz : v (empty Z d) = 0) (hs : 1 ≤ s) (hs' : s ≤ d) :
    L^(2*s) * en (read (spike v) f s) ≤ 40^s * 32 * Jade.scale d ξ := by
  have he : down Z d * spike (up Z d *ᵥ v) = spike v := by
    rw [spike,spike,mul_vecMulVec,mulVec_mulVec,Sobolev.right,one_mulVec]
  have hc : Cost (spike (Jet.one Z d)) (((16:ℝ)/16)^2) := by
    norm_num
    exact cost_one (spike_cost (one_en Z d).le)
  have h := a.invert b (by norm_num : (1:ℝ) ≤ 16) hc (unit_factor hz) (spike_cost hv) hs hs'
  rw [he,show (2:ℝ)*16=32 by norm_num] at h
  exact h

end LogRank.Jade
