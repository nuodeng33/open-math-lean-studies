module

public import LogRank.SobolevKernel
public import LogRank.DoubleMarkRead

/-! Pass the linear weight through occupied slots at quadratic input damping. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

open DoubleMark (boost boost_short boost_dilate boost_cost)

private theorem dilate_cost (hs : s ≤ d) (hf : en (dilate ((d:ℝ)^2) f) ≤ 1) :
    en (dilate s (dilate (d:ℝ) f)) ≤ 1 := by
  apply le_trans _ hf
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (f a),mul_pow _ (f a)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply pow_le_pow_left₀ (by positivity) _ _
  rw [sq (d:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

private theorem square_cost (hs : s ≤ d) (hh : Moment.Contractive H)
    (hf : en (dilate ((d:ℝ)^2) f) ≤ 1) :
    en (read H (dilate (d:ℝ) (concat f f)) s) ≤ (d:ℝ)+1 := by
  apply (read_grade hh _ _).trans
  rw [grade_concat,grade_concat]
  have hc := dilate_cost hs hf
  exact (concat_cost _ _).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn _) hc).trans hc))

theorem raw (hd : 1 ≤ d) (hs : s ≤ d) (hf : en (dilate ((d:ℝ)^2) f) ≤ 1)
    (hh : Probe v t H) :
    (d:ℝ)^(2*s) * en (read H (concat f f) s) ≤ (d:ℝ)+1 := by
  have hR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hq := square_cost hs (boost_short hR hh.short hh.empty) hf
  rwa [boost_dilate hR,en_factor,← pow_mul,Nat.mul_comm s 2] at hq

theorem perturb (hd : 1 ≤ d) (hs : s ≤ d) (hf : en (dilate ((d:ℝ)^2) f) ≤ 1)
    (hh : Probe v t H) (hp : Moment.Contractive P)
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2)) :
    (d:ℝ)^(2*s) * en (read H (concat f f) s - read (P*H) (concat f f) s) ≤
      4^s * (η^2*t^2) * ((d:ℝ)+1) := by
  have hR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hz (i) : (P*H) (empty Z d) i = 0 := by simp [Matrix.mul_apply,hp₀]
  have hf' : Cost (boost (d:ℝ) H - boost (d:ℝ) (P*H)) (η^2*t^2) := by
    have he := boost_cost hR (hh.projected_cost hr)
      (fun i => by rw [Matrix.sub_apply,hh.empty,hz,sub_zero])
    rwa [boost,Matrix.mul_sub,smul_sub] at he
  have hq := read_sensitivity (boost_short hR hh.short hh.empty)
    (boost_short hR (projected_short hp hh.short) hz) (by positivity) hf'
    (dilate (d:ℝ) (concat f f)) s
  rw [boost_dilate hR,boost_dilate hR,← smul_sub,en_factor,← pow_mul,Nat.mul_comm s 2] at hq
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  exact hq.trans (mul_le_mul_of_nonneg_left (square_cost hs hi hf) (by positivity))

end LogRank.Square.Fast.Sobolev
