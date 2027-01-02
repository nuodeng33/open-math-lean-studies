module

public import LogRank.ScoriaPeak

/-! An absolute exclusion of late peaks by backward propagation from a bounded endpoint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

theorem bare_exp (h : ℕ) : bare h ≤ exp (18*h) := by
  have ha (n : ℕ) : (2:ℝ)^n ≤ exp n := by
    have h₁ := Real.add_one_le_exp 1
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [h₁]) n
    rwa [← exp_natCast_mul,mul_one] at hv
  unfold bare
  apply (mul_le_mul (ha (15*h)) (mul_le_mul (ha h)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h:ℝ)) (exp_pos _).le)
      (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le).trans_eq
  rw [← exp_add,← exp_add,← exp_add]
  push_cast
  ring_nf

theorem terminal_control (hf : DegreeLE f k) (hk : k+k = h) (hd : 1 ≤ h)
    (hz : f (Jet.empty Z h) = 0) (ha : 1 ≤ α)
    (hg : en (dilate ((h:ℝ)*α) f) ≤ 1) (hc : 0 ≤ c)
    (N : ℕ) (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) :
    let L := labels u B κ₀ κ₁ N
    let q := signal u B κ₀ κ₁ α N f
    fourth h L c q (bandTime (N+1)) ≤ exp (6*c*h + 18*h) := by
  intro L q
  let T := bandTime (N+1)
  let O := signal u B κ₀ κ₁ α N (concat f f)
  have ho : Within h (O T) := showAt_within ..
  have he : O T = q T * q T := stop hf hk hd N u B κ₀ κ₁ α
  have hy : fourth h L c q T = sqMean h (warm L c T (O T)) := by rw [he]; rfl
  rw [exp_add]
  apply hy.le.trans
  exact (warm_bound ho hc L T).trans (mul_le_mul_of_nonneg_left
    ((bare_square hg hz ha le_rfl u B κ₀ κ₁).trans (bare_exp h)) (exp_pos _).le)

theorem rail (hs : Scale h m α c η) (hf : DegreeLE f k) (hk : k+k = h)
    (hz : f (Jet.empty Z h) = 0) (hg : en (dilate ((h:ℝ)*α) f) ≤ 1)
    (hr : Schedule (driverMatrix u B) h m (radius h α) (bandTime (N+1))
      (labels u B κ₀ κ₁ N) η) (ht : t ∈ Icc 0 (bandTime (N+1))) (φ : ℝ → ℝ) :
    value u B κ₀ κ₁ α N f φ c t ≤
      exp (-2 * φ t + (8*η*(bandTime (N+1)-t) + (6*c*h+18*h))) := by
  have hb := hr.budget (bandTime_nonneg _) hs.small hs.heat hs.upper
  have he := hb.fourth_le (track hs N u f B κ₀ κ₁) (fun _ => field_within hf _ _ _ _ _)
    hk.le ht.1 ht.2 le_rfl
  rw [exp_add,exp_add (8*η*_)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (terminal_control hf hk hs.pos hz hs.base hg hs.heat N u B κ₀ κ₁) (exp_pos _).le))
    (exp_pos _).le

end LogRank.Scoria
