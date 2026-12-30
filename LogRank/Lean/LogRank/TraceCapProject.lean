module

public import LogRank.TraceCapRead

/-! Project at the total weight cap under an arbitrary per-letter change of scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem project (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (hband : ∀ v : Key Z (d+d) → ℝ, v ∈ broad w (2*W) z x → en v ≤ 1 →
        (((d+d:ℕ):ℝ)+1)*en (missed w W (2*k) v) ≤ ε^2 →
        |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate (Nat.le_add_right d d) v|^4 ≤
          (2:ℝ)^(122*(2*k)) * ξ) :
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z i-inflate r z x) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  let p := damp Z d L *ᵥ f
  let u := attenuate r (prolong (D := d+d) p)
  let g := E₀ w (2*W) (inflate r z) x *ᵥ u
  have hd : d ≤ d+d := by omega
  have hcap : G ≤ 2*W := by omega
  have hu : Low w (2*W) u := by
    intro b hb
    unfold u attenuate prolong
    split
    · next hlen =>
      unfold p
      rw [damp_apply,hg ⟨b.val,hlen⟩ (hcap.trans_lt hb),mul_zero,zero_div]
    exact zero_div _
  have hp (v : Key Z (d+d) → ℝ) (hv : v ∈ broad w (2*W) (inflate r z) x) :
      g ⬝ᵥ v = p ⬝ᵥ truncate hd (attenuate r v) := by
    unfold g
    rw [dotProduct_comm,E₀_dot _ _ _ _ hv,dotProduct_comm]
    exact pairing_lift hd p r v
  have hv (i : X) : Jet.eval (inflate r z i-inflate r z x) ⬝ᵥ g = Jet.eval (z i-z x) ⬝ᵥ p := by
    rw [dotProduct_comm,hp _ (space_le _ _ _ _ (eval_mem _ _ i)),attenuate_eval hr.1,
      dotProduct_comm]
    rfl
  refine ⟨g,E₀_low _ _ _ _ hu,?_,hv,?_⟩
  · simpa only [sub_self,smul_zero,eval_zero,one_dot,p,damp_empty,hz] using hv x
  apply en_pairing_bound _ (E₀_mem _ _ _ _ u) (by positivity)
  intro v hm hv'
  rw [hp v hm]
  have hv₀ := (attenuate_en hr.1 v).trans hv'
  exact LinearRecovery.broad_pair_bound hd hk hf hl ht hξ hε hv₀
    (hband _ (broad_attenuate hr.1 z x hm) hv₀ (tail hr v hv'))

end LogRank.Grade.TraceCap
