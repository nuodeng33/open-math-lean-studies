module

public import LogRank.HorizonWatch
public import LogRank.DeepRadius

/-! Recover every sign difference at the same final radius with the relaxed tolerance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


variable {g : X → Y → Bool}

theorem renew {x : X} {y : Y} {f : Key Z (2*K) → ℝ}
    (hk : 1 ≤ k) (hkK : k ≤ K) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hd : 2*K+2*K+1 ≤ b) (hm : 10 ≤ m)
    (hn : Normalized g z T b m K x y f)
    (e : Morph w (2*B) z u z' (2*K)) (hw : RangeOK u (2*B))
    (hg : 1 ≤ B) (hlow : Low w B f)
    (h : let p := damp V (2*K) ((v:ℝ)^28) *ᵥ e.op *ᵥ f
         Screen u (2*B) (((v:ℝ)^28) • z') x (concat p p +
           correction g b m x y • p) k ((v:ℝ)^28) (target b))
    (hy : y ∈ T x) : Fits g (raised v z') u b (m-1) (4*K) (8*k*B) x y := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk (budget_relax hv) hb)
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero f).trans hn.at_zero
  obtain ⟨hl,hp⟩ := Horizon.scale hk hv hb
  have hL : 1 ≤ (v:ℝ)^28 :=
    le_trans (by exact_mod_cast (show 1 ≤ 2*k by omega)) hl
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast (by have := budget_v (budget_relax hv); omega : 1 ≤ v)
  have hsmall : target b ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (b_one h₂))
    (by have := b_pos h₂; positivity)
  let z₂ := ((v:ℝ)^28) • z'
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := screen_recover u (2*B) z₂ x hw (by omega)
    (e.keeps (hlow.mono (by omega))) hk (by omega) hf hz hl hp
    ((p_pos h₂).trans_le (relax h₂)) hsmall _ (one_le_pow₀ hv') (tail hk hv hb hd)
    (correction g b m x y) ((correction_small g h₂ hm x y).trans (relax h₂)) h
  have hq := hcost.trans (Horizon.fee hk hv hb hd)
  have heq : en q ≤ 1/(b:ℝ)^2 := by
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hq
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show 8*k*B = 2*(2*k*(2*B)) by ring]
  refine ⟨(b:ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact unscale_energy h₂ (by omega) heq
  intro i
  have hi (u : X) : raised v z' u = (v:ℝ)^4 • z₂ u := by
    change (v:ℝ)^16 • ((v:ℝ)^16 • z' u) = (v:ℝ)^4 • ((v:ℝ)^28 • z' u)
    rw [smul_smul,smul_smul,← pow_add,← pow_add]
  rw [hi i,hi x]
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) ((v:ℝ)^28) *ᵥ e.op *ᵥ f) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ f) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (b_pos h₂).ne') _

end LogRank.Horizon
