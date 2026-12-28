module

public import LogRank.HorizonPair

/-! Weighted recovery using just the orders that survive the damping check. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Equiv Finset Matrix Jet Compression Square
open scoped Classical

variable {X Z : Type} [Fintype Z] {d k : ℕ} {f : Key Z d → ℝ} {ε L : ℝ}

/-- Projection at twice the short-word weight bound preserves support and all
evaluations. The energy estimate depends on the monitored length `k`. -/
theorem screen_recover (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hw : RangeOK w G) (hG : 1 ≤ G) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε) (he' : ε ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Screen w G z x (concat p p + a • p) k L ε) :
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*(2*k*G)) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2 * (((2*k:ℕ):ℝ)+1))^(64*(2*k)) * ((d:ℝ)+1) * ε := by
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
  exact screen_pair_bound hw hd le_rfl hkd hk hf hz hl ht ha he he' hwatch
    (broad_attenuate hr.1 z x hm) ((attenuate_en hr.1 v).trans hv')
    (attenuate_tail hr v hv')

end LogRank.Horizon
