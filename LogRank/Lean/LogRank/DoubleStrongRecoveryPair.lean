module

public import LogRank.DoubleStrongRecoveryMeasure

/-! Combine the short pairing and the physical tail, then project
at the enlarged points while leaving the final tail scale unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression Square
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k : ℕ} {f : Key Z d → ℝ} {ε L δ : ℝ}

theorem broad_pair_bound (hd : d ≤ D) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he' : ε ≤ 1) (hδ : 0 < δ) (hε : ε = δ^4)
    {v : Key Z D → ℝ} (hv : en v ≤ 1)
    (hlo : |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(120*(2*k)) * (64*((d:ℝ)+1)*δ^7)) :
    |(damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(128*(2*k)) * ((d:ℝ)+1) * δ^7 := by
  let p := damp Z d L *ᵥ f
  let j := 120*(2*k)
  have hδ' : δ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) zero_le_one
    rw [one_pow,← hε]
    exact he'
  have hhi : |above k p ⬝ᵥ truncate hd v|^4 ≤ δ^7 := by
    have hg : (above k p ⬝ᵥ truncate hd v)^2 ≤ ε^2 :=
      (Angle.cs _ _).trans ((mul_le_of_le_one_right (en_nn _)
        ((truncate_en _ _).trans hv)).trans (damp_tail_one hf hk hl ht))
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) hg 2).trans
      (by rw [hε,← pow_mul,← pow_mul]
          exact pow_le_pow_of_le_one hδ.le hδ' (by decide))
  have hbase := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2))
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d:ℝ)+1)
  change |p ⬝ᵥ truncate hd v|^4 ≤ _
  rw [← lowBand_plus k p,add_dotProduct]
  apply (fourth_split _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num)).trans
  have hh : 520 ≤ (2:ℝ) ^ (8*(2*k)) :=
    (by norm_num : (520:ℝ) ≤ 2^10).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [show 128*(2*k) = 8*(2*k)+j by unfold j; omega,pow_add]
  have hb := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (zero_le_one.trans hbase) (pow_nonneg hδ.le 7))
  unfold j at *
  linarith only [hb,mul_le_mul_of_nonneg_right hbase (pow_nonneg hδ.le 7)]

theorem project (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hG : 1 ≤ G) (hg : Low w G f)
    (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he' : ε ≤ 1) (hδ : 0 < δ) (hε : ε = δ^4)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (hband : ∀ v : Key Z (d+d) → ℝ, v ∈ broad w (2*(2*k*G)) z x → en v ≤ 1 →
        (((d+d:ℕ):ℝ)+1)*en (above (2*k) v) ≤ ε^2 →
        |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate (Nat.le_add_right d d) v|^4 ≤
          (2:ℝ)^(120*(2*k)) * (64*((d:ℝ)+1)*δ^7)) :
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*(2*k*G)) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ((d:ℝ)+1) * δ^7 := by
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
  exact broad_pair_bound hd hk hf hl ht he' hδ hε hv₀
    (hband _ (broad_attenuate hr.1 z x hm) hv₀ (attenuate_tail hr v hv'))

end LogRank.Grade.DoubleMark.Strong
