module

public import LogRank.IrisMotion

/-! The visible part of an original mark is paid by two ordinary derivatives, with no matrix inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}
variable {M : Matrix I (I × I) ℝ} {w v : I → ℝ}

private theorem residue_arg (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (r : ℝ) (i : I) :
    let y := chart M d w x
    w i • ((r • x) i - (r • series M d y) i) =
      (1 - w i) • (r • y) i := by
  let y := chart M d w x
  have he : y i = w i • (x i - (series M d y i - y i)) :=
    congrFun (chart_fixed hx hd hp M w) i
  have ht : w i • (x i - series M d y i) = (1-w i) • y i := by
    rw [sub_smul,one_smul,eq_sub_iff_add_eq,← smul_add]
    rw [show x i - series M d y i + y i = x i - (series M d y i - y i) by abel]
    exact he.symm
  simp only [Pi.smul_apply]
  rw [← smul_sub,smul_comm (w i) r,ht,smul_comm]

theorem weighted_residue (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (r : ℝ) (i : I) :
    (w i:ℂ) • residue d L r x M w v i =
      ((1-w i:ℝ):ℂ) • start v⁻¹ (picture M d r w v x L) i := by
  have he := start_display (hx.chart_pos M d w) hp hv L (fun _ => 1) r
  have hh : (fun _ : I => (1:ℝ))/v = v⁻¹ := by funext i; simp
  rw [hh,tint_one] at he
  rw [residue,moved_show,picture,he,← showAt_smul,← showAt_smul,residue_arg hx hd hp]

theorem visible_mark (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (i : I) :
    let F := picture M d r w v x L
    (w i:ℂ) • ((r:ℂ) • moved d L r x M w v (x i)) =
      (w i:ℂ) • liftSeries M d r v F i +
        ((1-w i:ℝ):ℂ) • start v⁻¹ F i := by
  have he := weighted_residue hx hd hp hv L M w r i
  rw [residue_split hx hp hr hv,smul_sub] at he
  exact (sub_eq_iff_eq_add'.mp he)

end LogRank.Iris
