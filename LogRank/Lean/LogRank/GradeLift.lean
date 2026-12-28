module

public import LogRank.GradeWatch
public import LogRank.DeepRadius

/-! Recover the original sign differences on every row with one fewer power of the base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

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

theorem refit {x : X} {y : Y} {f : Key Z (2*K) → ℝ}
    (hk : 1 ≤ k) (hkK : k ≤ K) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hd : 2*K+2*K+1 ≤ b) (hm : 10 ≤ m)
    (hn : Normalized g z T b m K x y f)
    (e : Morph w (2*B) z u z' (2*K)) (hw : RangeOK u (2*B))
    (hg : 1 ≤ B) (hlow : Low w B f)
    (h : let p := damp V (2*K) ((v:ℝ)^16) *ᵥ e.op *ᵥ f
         Watched u (2*B) (((v:ℝ)^16) • z') x (concat p p +
           correction g b m x y • p) k (precision b))
    (hy : y ∈ T x) : Fits g (raised v z') u b (m-1) (4*K) (8*k*B) x y := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero f).trans hn.at_zero
  obtain ⟨hl,hp⟩ := budget_scale hk hv hb
  have hL : 1 ≤ (v:ℝ)^16 :=
    le_trans (by exact_mod_cast (show 1 ≤ 2*k by omega)) hl
  let z₂ := ((v:ℝ)^16) • z'
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := recover u (2*B) z₂ x hw (by omega)
    (e.keeps (hlow.mono (by omega))) hk (by omega) hf hz hl hp
    (p_pos h₂) (p_small h₂) _ hL (budget_tail hk hv hb hd)
    (correction g b m x y) (correction_small g h₂ hm x y) h
  have hq := hcost.trans (budget_price hk hv hb hd)
  have heq : en q ≤ 1/(b:ℝ)^2 := by
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hq
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show 8*k*B = 2*(2*k*(2*B)) by ring]
  refine ⟨(b:ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact unscale_energy h₂ (by omega) heq
  intro i
  change Jet.eval ((v:ℝ)^16 • z₂ i - (v:ℝ)^16 • z₂ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) ((v:ℝ)^16) *ᵥ e.op *ᵥ f) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ f) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (b_pos h₂).ne') _

end LogRank.Grade
