module

public import LogRank.DeepMonitoring

/-! Recover every sign difference at the next budget, including the long coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}



variable {K v : ℕ} {g : X → Y → Bool}

def raised (v : ℕ) (z : X → Z → ℝ) : X → Z → ℝ :=
  ((v:ℝ)^16) • (((v:ℝ)^16) • z)

theorem deep_lift {x : X} {y : Y} {f : Key Z (2*K) → ℝ}
    (hk : 1 ≤ k) (hkK : k ≤ K) (hv : 2^(32768*k^2) ≤ v) (hb : b = v^k)
    (hd : 2*K ≤ 2^(3*k)) (hm : 10 ≤ m)
    (hn : Normalized g z T b m K x y f)
    (e : Recoding z z' (2*K))
    (h : let p := damp V (2*K) ((v:ℝ)^16) *ᵥ e.op *ᵥ f
         Square.Monitored (((v:ℝ)^16) • z') x (concat p p +
           correction g b m x y • p) k (precision b))
    (hy : y ∈ T x) : Represents g (raised v z') b (m-1) (4*K) x y := by
  have hr := deep_room hk hv hb
  have h₂ : 2 ≤ b := le_trans (by decide) (room_base hr)
  have hs := deep_physical hr hd
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero f).trans hn.at_zero
  obtain ⟨hl,hp⟩ := deep_scale hk hv hb
  have hL : 1 ≤ (v:ℝ)^16 :=
    le_trans (by exact_mod_cast (show 1 ≤ 2*k by omega)) hl
  let z₂ := ((v:ℝ)^16) • z'
  obtain ⟨w,hw,hval,hcost⟩ := Square.refit_deep z₂ x hk (by omega) hf hz hl hp
    (p_pos h₂) (p_small h₂) _ hL (deep_tail hk hv hb hs)
    (correction g b m x y) (correction_small g h₂ hm x y) h
  have hq := hcost.trans (deep_price hk hv hb hs)
  have hg : en w ≤ 1/(b:ℝ)^2 := by
    rw [one_div]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hq
  rw [show 4*K = 2*K + 2*K by omega]
  refine ⟨(b:ℝ)^m • w,?_,?_,?_⟩
  · rw [Pi.smul_apply,hw,smul_zero]
  · rw [Square.en_factor]
    exact unscale_energy h₂ (by omega) hg
  intro i
  change Jet.eval ((v:ℝ)^16 • z₂ i - (v:ℝ)^16 • z₂ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) ((v:ℝ)^16) *ᵥ e.op *ᵥ f) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ f) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (b_pos h₂).ne') _

end LogRank.Rounds
