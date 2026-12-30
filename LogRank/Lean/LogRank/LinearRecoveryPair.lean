module

public import LogRank.LinearRecoveryScale
public import LogRank.DoubleStrongRecoveryPair

/-! Combine the retained pairing with the unmonitored tail, then project. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.LinearRecovery

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge watched_measure)
variable {X Z : Type} [Fintype Z] {d D k G : ℕ} {w : Z → ℕ} {a ε L ξ : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem broad_pair_bound (hd : d ≤ D) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    {v : Key Z D → ℝ} (hv : en v ≤ 1)
    (hlo : |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(122*(2*k)) * ξ) :
    |(damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(128*(2*k)) * ξ := by
  let p := damp Z d L *ᵥ f
  let j := 122*(2*k)
  have hhi : |above k p ⬝ᵥ truncate hd v|^4 ≤ ξ := by
    have hg : (above k p ⬝ᵥ truncate hd v)^2 ≤ ε^2 :=
      (Angle.cs _ _).trans ((mul_le_of_le_one_right (en_nn _)
        ((truncate_en _ _).trans hv)).trans (damp_tail_one hf hk hl ht))
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) hg 2).trans
      (by rw [← pow_mul]; exact hε)
  have hbase : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  change |p ⬝ᵥ truncate hd v|^4 ≤ _
  rw [← lowBand_plus k p,add_dotProduct]
  apply (fourth_split _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num)).trans
  have hh : 16 ≤ (2:ℝ) ^ (6*(2*k)) :=
    (by norm_num : (16:ℝ) ≤ 2^4).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [show 128*(2*k) = 6*(2*k)+j by unfold j; omega,pow_add]
  have hb := mul_le_mul_of_nonneg_right hh (mul_nonneg (zero_le_one.trans hbase) hξ.le)
  unfold j at *
  linarith only [hb,mul_le_mul_of_nonneg_right hbase hξ.le]

theorem project (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hG : 1 ≤ G) (hg : Low w G f)
    (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (hband : ∀ v : Key Z (d+d) → ℝ, v ∈ broad w (2*(2*k*G)) z x → en v ≤ 1 →
        (((d+d:ℕ):ℝ)+1)*en (above (2*k) v) ≤ ε^2 →
        |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate (Nat.le_add_right d d) v|^4 ≤
          (2:ℝ)^(122*(2*k)) * ξ) :
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*(2*k*G)) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  let p := damp Z d L *ᵥ f
  let r := fun _ : Z => R
  let u := attenuate r (prolong (D := d+d) p)
  let g := E₀ w (2*(2*k*G)) (inflate r z) x *ᵥ u
  have hd : d ≤ d+d := by omega
  have hr : ScaleOK r (2*k) (d+d) ε := scale_constant R hR hs
  have hcap : G ≤ 2*(2*k*G) := by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < 2*k by omega) hG
    omega
  have hu : Low w (2*(2*k*G)) u := by
    intro b hb
    unfold u attenuate prolong
    split
    · next hlen =>
      unfold p
      rw [damp_apply,hg ⟨b.val,hlen⟩ (hcap.trans_lt hb),mul_zero,zero_div]
    exact zero_div _
  have hp (v : Key Z (d+d) → ℝ) (hv : v ∈ broad w (2*(2*k*G)) (inflate r z) x) :
      g ⬝ᵥ v = p ⬝ᵥ truncate hd (attenuate r v) := by
    unfold g
    rw [dotProduct_comm,E₀_dot _ _ _ _ hv,dotProduct_comm]
    exact pairing_lift hd p r v
  have hv (i : X) : Jet.eval (R • (z i-z x)) ⬝ᵥ g = Jet.eval (z i-z x) ⬝ᵥ p := by
    rw [smul_sub]
    change Jet.eval (inflate r z i-inflate r z x) ⬝ᵥ g = _
    rw [dotProduct_comm,hp _ (space_le _ _ _ _ (eval_mem _ _ i)),attenuate_eval hr.1,
      dotProduct_comm]
    rfl
  refine ⟨g,E₀_low _ _ _ _ hu,?_,hv,?_⟩
  · simpa only [sub_self,smul_zero,eval_zero,one_dot,p,damp_empty,hz] using hv x
  apply en_pairing_bound _ (E₀_mem _ _ _ _ u) (by positivity)
  intro v hm hv'
  rw [hp v hm]
  have hv₀ := (attenuate_en hr.1 v).trans hv'
  exact broad_pair_bound hd hk hf hl ht hξ hε hv₀
    (hband _ (broad_attenuate hr.1 z x hm) hv₀ (attenuate_tail hr v hv'))

end LogRank.Grade.LinearRecovery
