module

public import LogRank.AdjoinCols

/-! Homogeneity in the tested columns recovers both unscaled copies at every order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
    {h K d s : ℕ} {g u : Coef Z h} {P : Op Z h} {ρ ε δ α : ℝ}

omit [Fintype I] in
theorem read_scale (H : Matrix (Key Z h) I ℝ) (q : Coef Z h) (c : ℝ) (s : ℕ) :
    read (c • H) q s = c^s • read H q s := by
  induction s generalizing q with
  | zero =>
    funext y
    rw [pow_zero,one_smul,read_nil,read_nil]
  | succ s ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read _ _ _ (Match.cons i x) = (c^(s+1) • read H q (s+1)) (Match.cons i x)
    rw [Pi.smul_apply,smul_eq_mul,read_step,read_step,mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [ih,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,pow_succ]
      ring

theorem unscale (H : Matrix (Key Z h) I ℝ) (G : Matrix (Key Z h) J ℝ)
    (q : Coef Z h) (s : ℕ) :
    en (read (fromCols H G) q s) = 4^s * en (read (halfCols H G) q s) := by
  rw [halfCols,read_scale,en_factor,← mul_assoc,← pow_mul,Nat.mul_comm s,
    pow_mul,← mul_pow]
  norm_num

theorem pair_screen (ho : Fold.Screen K d s ρ ε δ α g u P)
    {H B : Matrix (Key Z h) I ℝ} {G : Matrix (Key Z h) J ℝ} {R M N T a b : ℝ}
    (hh : Contractive H) (hg : Contractive G) (hz : ∀ i, G (Jet.empty Z h) i = 0)
    (he : H = hankel u * B) (hb : Cost B (R^2)) (hm : Angle.mass B ≤ M)
    (hn : Angle.mass H ≤ N) (ht : Angle.mass G ≤ T)
    (ha : 0 ≤ a) (hc : Cost (H-P*H) a) (hb' : 0 ≤ b) (hd : Cost (G-P*G) b) :
    α^(2*s) * en (read (fromCols H G) (concat g g) s) ≤
      4^s * Fold.screenCost K d h s ρ ε δ R M T (N+T) (a+b) := by
  let D : Matrix (Key Z h) J ℝ := 0
  have hz₀ (i) : H (Jet.empty Z h) i = 0 := by rw [he]; simp [Matrix.mul_apply,hankel_empty]
  have hD : Cost D 0 := by intro x; simp [D,en]
  have hmD : Angle.mass D ≤ 0 := by simp [D,Angle.mass_sum]
  rw [unscale,mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    (rectangular ho _ (short_halfCols hh hg) ?_ (halfCols B D) _ _ _ _ _ ?_ ?_ ?_
      (mass_halfCols hn ht) (add_nonneg ha hb') ?_) (by positivity)
  · rintro (i|i) <;> simp [halfCols,hz₀,hz]
  · simpa only [add_zero] using cost_halfCols_le (sq_nonneg _) le_rfl hb hD
  · simpa only [add_zero] using mass_halfCols hm hmD
  · rw [mul_halfCols,sub_halfCols,← he,sub_self,show D = 0 from rfl,Matrix.mul_zero,sub_zero]
    have hz' : Angle.mass (0 : Matrix (Key Z h) I ℝ) ≤ 0 := by simp [Angle.mass_sum]
    simpa only [zero_add] using mass_halfCols hz' ht
  rw [mul_halfCols,sub_halfCols]
  exact cost_halfCols_le ha hb' hc hd

end LogRank.Adjoin
