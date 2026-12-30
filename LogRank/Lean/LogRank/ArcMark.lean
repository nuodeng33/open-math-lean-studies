module

public import LogRank.ArcMarkPatch
public import LogRank.ArcMarkEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ}

theorem rate_parameters {h k d : ℕ} {u : ℝ} (hh : h ≤ k) (hk : k+k = d)
    (hu : u^2*h ≤ (d:ℝ)) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ b^2*u^2 ≤ 1 ∧ 1 ≤ (64:ℝ)^h * markRate a b k h ^ 2 := by
  by_cases hd : d = 0
  · have hz : h = 0 := by omega
    exact ⟨1,0,by norm_num,by norm_num,by simp [hz,markRate]⟩
  have hd' : (0:ℝ) < d := by positivity
  let t := (h:ℝ)/d
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 2*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ hd',one_mul]
    exact_mod_cast (show 2*h ≤ d by omega)
  have he : (k:ℝ)*(2*t) = h := by
    have hkd : (k:ℝ)*2 = d := by exact_mod_cast (show k*2 = d by omega)
    unfold t
    rw [← mul_assoc,hkd,mul_div_cancel₀ _ hd'.ne']
  have hv : t*u^2 ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ hd',one_mul,mul_comm]
    exact hu
  have hq : Real.sqrt (1-t) ^ 2 + Real.sqrt t ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith),Real.sq_sqrt ht,sub_add_cancel]
  refine ⟨Real.sqrt (1-t),Real.sqrt t,hq,?_,rate_cost hh hq ?_ ?_⟩ <;>
    rw [Real.sq_sqrt ht]
  · exact hv
  · exact ht'
  · exact he

theorem marked_bound (r : ℝ) (H : Op Z d) (f : Coef Z d)
    {G J : Op Z d} {u : ℝ} {h k : ℕ} (hh : h ≤ k) (hk : k+k = d)
    (hu : u^2*h ≤ (d:ℝ)) (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    (k.descFactorial h:ℝ)^2 *
      ((r^h)^4 * vsq d (doubled r (H * patch G J u) (H*G) f (k-h) h)) ≤
      (64:ℝ)^h * energy r (H*J) f k d := by
  obtain ⟨a,b,ha,hb,hm⟩ := rate_parameters hh hk hu
  have hc := patch_short ha hb hG gG hJ gJ hg
  have hd := marked r a b (H*J) G (patch G J u) f hh hk.le hc
  have hj := nested_rev hG hJ hg
  have he : J * patch G J u = patch G J u := by
    rw [patch,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,hj,gJ]
  rw [Matrix.mul_assoc H J,he,Matrix.mul_assoc H J,hj] at hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 64^h))
  rw [← mul_assoc ((64:ℝ)^h)]
  exact le_mul_of_one_le_left (mul_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity : 0 ≤ (r^h)^4) (vsq_nn _))) hm

theorem marked_sum (r : ℝ) (H : Op Z d) (f : Coef Z d)
    {G J : Op Z d} {u : ℝ} {h k : ℕ} (hh : h ≤ k) (hk : k+k = d)
    (hu : u^2*h ≤ (d:ℝ)) (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    (k.descFactorial h:ℝ)^2 * ((r^h)^4 *
      (∑ x, ∑ y, sqMean d (fun g => jets r (H * patch G J u) (H*G) f (k-h) h x g *
        jets r (H * patch G J u) (H*G) f (k-h) h y g))) ≤
      (64:ℝ)^h * energy r (H*J) f k d := by
  have hm := marked_bound r H f hh hk hu hG gG hJ gJ hg
  rw [vsq,Fintype.sum_prod_type] at hm
  exact hm

end LogRank.Square.Fast.Arc
