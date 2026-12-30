module

public import LogRank.ArcReadTransfer

/-! The measurement weight can be any real number at least one.  The input
damping is the product of that weight and the word cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}

variable {v : Coef Z d} {t η : ℝ} {P : Op Z d}

open DoubleMark (boost boost_short boost_dilate boost_cost)

private theorem damped (hl : 1 ≤ L) (hs : s ≤ d) (hh : Moment.Contractive H)
    (hf : en (dilate (d*L) f) ≤ 1) :
    en (read H (dilate L (concat f f)) s) ≤ (d:ℝ)+1 := by
  have hL := zero_le_one.trans hl
  have hu : en (dilate s (dilate L f)) ≤ 1 := by
    apply le_trans _ hf
    rw [en_sum,en_sum]
    refine sum_le_sum fun a _ => ?_
    rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (f a),mul_pow _ (f a)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hL) _
  apply (read_grade hh _ _).trans
  rw [grade_concat,grade_concat]
  exact (concat_cost _ _).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn _) hu).trans hu))

theorem probe_bound (hl : 1 ≤ L) (hs : s ≤ d) (hf : en (dilate (d*L) f) ≤ 1)
    (hh : Probe v t H) :
    L^(2*s) * en (read H (concat f f) s) ≤ (d:ℝ)+1 := by
  have hq := damped hl hs (boost_short hl hh.short hh.empty) hf
  rwa [boost_dilate hl,en_factor,← pow_mul,Nat.mul_comm s 2] at hq

theorem probe_change (hl : 1 ≤ L) (hs : s ≤ d) (hf : en (dilate (d*L) f) ≤ 1)
    (hh : Probe v t H) (hp : Moment.Contractive P)
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2)) :
    L^(2*s) * en (read H (concat f f) s - read (P*H) (concat f f) s) ≤
      4^s * (η^2*t^2) * ((d:ℝ)+1) := by
  have hz (i) : (P*H) (empty Z d) i = 0 := by simp [Matrix.mul_apply,hp₀]
  have hb : Cost (boost L H - boost L (P*H)) (η^2*t^2) := by
    have he := boost_cost hl (hh.projected_cost hr)
      (fun i => by rw [Matrix.sub_apply,hh.empty,hz,sub_zero])
    rwa [boost,Matrix.mul_sub,smul_sub] at he
  have hq := read_sensitivity (boost_short hl hh.short hh.empty)
    (boost_short hl (projected_short hp hh.short) hz) (by positivity) hb
    (dilate L (concat f f)) s
  rw [boost_dilate hl,boost_dilate hl,← smul_sub,en_factor,← pow_mul,Nat.mul_comm s 2] at hq
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  exact hq.trans (mul_le_mul_of_nonneg_left (damped hl hs hi hf) (by positivity))

private theorem overhead (hd : 1 ≤ d) (hs : s ≤ d) :
    4*(4:ℝ)^s*((d:ℝ)+2) ≤ 2^(12*d) := by
  have hb : (d:ℝ)+2 ≤ 2^(d+1) := by
    exact_mod_cast (show d+2 ≤ 2^(d+1) from Nat.lt_two_pow_self)
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4*4^s)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem read_price (hd : 1 ≤ d) (hl : 1 ≤ L) (hs : s ≤ d)
    (hf : en (dilate (d*L) f) ≤ 1) (hv : en v ≤ 1) (hh : Probe v t H) (ht : 1 ≤ t)
    (h : 1 ≤ X ∨ (t*η)^2 ≤ X) (hp : Moment.Contractive P)
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hw : L^(2*s)*en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    L^(2*s)*en (read H (concat f f) s) ≤ (2:ℝ)^(12*d)*X := by
  have h₄ : (1:ℝ) ≤ 4^s := one_le_pow₀ (by norm_num)
  have hg := overhead hd hs
  rcases h with h|h
  · apply (probe_bound hl hs hf hh).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h)
    apply le_trans _ hg
    exact (show (d:ℝ)+1 ≤ d+2 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [h₄]))
  let x := read H (concat f f) s
  let y := read (P*H) (concat f f) s
  let u := L^(2*s)
  let M := (4:ℝ)^s*((d:ℝ)+2)
  have hx : u * en (x-y) ≤ M * (t*η)^2 := by
    apply (probe_change hl hs hf hh hp hp₀ hr).trans
    apply (mul_le_mul_of_nonneg_left (show (d:ℝ)+1 ≤ d+2 by linarith)
      (by positivity : 0 ≤ 4^s * (η^2*t^2))).trans_eq
    unfold M
    ring
  have hy : u * en y ≤ M * (t*η)^2 := by
    have hm : 1+Angle.mass H ≤ t^2*((d:ℝ)+2) := by
      linarith only [hh.mass hv,one_le_pow₀ (n := 2) ht]
    apply (hw.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans
    rw [show η^2*(t^2*((d:ℝ)+2)) = ((d:ℝ)+2)*(t*η)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h₄) (sq_nonneg _)
  have he : en x ≤ 2*(en (x-y)+en y) := by simpa using en_add (x-y) y
  have hu : 0 ≤ u := pow_nonneg (zero_le_one.trans hl) _
  have hq : u * en x ≤ 4*M*(t*η)^2 := by
    linarith only [mul_le_mul_of_nonneg_left he hu,hx,hy]
  rw [mul_assoc 4] at hg
  exact hq.trans (mul_le_mul hg h (sq_nonneg _) (by positivity))

end LogRank.Square.Fast.Arc
