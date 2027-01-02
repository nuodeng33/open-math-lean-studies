module

public import LogRank.NimbusTransfer

/-! Restrict a physical word measurement to a later genuine prefix. The discarded part pays just one squared operator defect. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nimbus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}
open Mica
variable {A B C : Op Z h} {M D t R₀ R₁ : ℝ} {m l : ℕ}

theorem truncate_probe (he : kernel u * B = A) (hb : Cost B D)
    (l : ℕ) : Cost ((down Z h * A) - down Z h * (Arc.G u l l * A)) (reg l * D) := by
  have hc := (Arc.G_res u l l).comp hb (reg_pos _).le
  rw [Matrix.sub_mul,Matrix.mul_assoc,he] at hc
  rw [← Matrix.mul_sub]
  intro x
  rw [← mulVec_mulVec]
  exact (down_short _).trans (hc x)

theorem read_offset (hf : en (dilate ((h:ℝ)*α) g) ≤ 1) (ha : 1 ≤ α) (hs : s ≤ h)
    (he : kernel u * B = A) (hh : Contractive A)
    (hb : Cost B D) (hd : 0 ≤ D) (l : ℕ) :
    α^(2*s) * en (read (down Z h * A) g s -
      read (down Z h * (Arc.G u l l * A)) g s) ≤ 4^s * (reg l * D) := by
  have hz (i) : (down Z h * A) (empty Z h) i = 0 := by
    rw [← physical he]
    simp [Matrix.mul_apply,hankel_empty]
  have hz' (i) : (down Z h * (Arc.G u l l * A)) (empty Z h) i = 0 := by
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply,(Arc.G_down_probe u (le_refl l)).empty]
  have hc := truncate_probe he hb l
  have hu := DoubleMark.boost_cost ha hc
    (fun i => by rw [Matrix.sub_apply,hz,hz',sub_zero])
  rw [Fold.boost_sub] at hu
  have h₀ := zero_le_one.trans ha
  have h₁ := projected_short down_short hh
  have h₂ := projected_short down_short (projected_short (Arc.G_short u l l) hh)
  have ht := read_sensitivity (DoubleMark.boost_short ha h₁ hz)
    (DoubleMark.boost_short ha h₂ hz') (mul_nonneg (reg_pos l).le hd) hu (dilate α g) s
  rw [DoubleMark.boost_dilate ha,DoubleMark.boost_dilate ha,← smul_sub,en_factor,
    ← pow_mul,Nat.mul_comm s 2] at ht
  refine ht.trans (mul_le_of_le_one_right (mul_nonneg (by positivity)
    (mul_nonneg (reg_pos l).le hd)) ?_)
  have hid : Contractive (1 : Op Z h) := by intro x; simp [Moment.test]
  apply (read_grade hid _ _).trans
  apply le_trans _ hf
  rw [en_sum,en_sum]
  refine sum_le_sum fun i _ => ?_
  rw [dilate,dilate,dilate,← mul_assoc,← mul_pow,mul_pow _ (g i),mul_pow _ (g i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) h₀) _) _) (sq_nonneg _)

end LogRank.Nimbus
