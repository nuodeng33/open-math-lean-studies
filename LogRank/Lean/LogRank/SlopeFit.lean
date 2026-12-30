module

public import LogRank.SlopeFitBudget
public import LogRank.DoubleStrongRecovery

/-! Refit a retained column using the stage precision. The point
dilation is independent of that precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V : Type} {a d k p m s B G K : ℕ} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype Z] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {U T : X → Finset Y} {g : X → Y → Bool}

private theorem watch_fit {F : X → Y → Key Z d → ℝ} {t : X → Y → ℝ}
    {e : Morph w G z u z' d} (h : Settings p s B k c)
    (ha₀ : 1 ≤ a) (ha : a ≤ 470) (hd : d+d+1 ≤ B)
    (ht : Clean e (fun x y => testColumn (F x y) (t x y)) U (2*(k:ℝ)) (2*k) (B^a))
    (x : X) (y : Y) (hy : y ∈ U x) :
    let q := damp V d (c^1002) *ᵥ e.op *ᵥ F x y
    Watched u G (c^1002 • z') x (concat q q + t x y • q) k (1/(B:ℝ)^(16*a-4)) := by
  intro q j _ hj H hh hp
  have hL := (Fit.scale h ha).1
  have h₀ : 0 < c^1002 := pow_pos (zero_lt_one.trans_le h.one) _
  have he (i) : (damp V d (c^1002) * H).col i ∈ Grade.pos u G z' x :=
    damp_pos _ _ _ _ h₀.ne' (hp i)
  have hj' : (j:ℝ) ≤ c^1002 := le_trans (by exact_mod_cast hj) hL
  have hv := ht x y hy _ hL H hh he j hj hj'
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at hv
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (normPrice_pos _)),← mul_assoc] at hv
  exact hv.trans (mul_le_mul (Fit.short h ha₀ hd)
    (le_add_of_nonneg_left zero_le_one) (Angle.mass_nn H) (sq_nonneg _))

theorem refit {x : X} {y : Y} {F : X → Y → Key Z (2*K) → ℝ}
    (h : Settings p s B k c) (ha₀ : 1 ≤ a) (ha : a ≤ 470) (hkK : k ≤ K)
    (hd : 2*K+2*K+1 ≤ B) (hm : 10 ≤ m) (hma : 16*a ≤ m+3)
    (hn : Normalized g z T B m K x y (F x y))
    (e : Morph w (2*G) z u z' (2*K)) (hw : RangeOK u (2*G))
    (hg : 1 ≤ G) (hlow : Low w G (F x y))
    (hclean : Clean e (fun x y => testColumn (F x y) (correction g B m x y))
      U (2*(k:ℝ)) (2*k) (B^a))
    (hy : y ∈ U x) (hy0 : y ∈ T x) :
    Fits g (up k c z') u B (m-(7*a-3)) (4*K) (8*k*G) x y := by
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero _).trans hn.at_zero
  obtain ⟨hl,hp⟩ := Fit.scale h ha
  have hL : 1 ≤ c^1002 := one_le_pow₀ h.one
  have h₀ := b_pos h.toParameters.lo
  have hε : 1/(B:ℝ)^(16*a-4) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (b_one h.toParameters.lo)) (by positivity)
  let z₂ := c^1002 • z'
  let z₃ := (2*(k:ℝ))^2 • z₂
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := Grade.DoubleMark.Strong.recover_base u (2*G) z₂ x hw
    (by omega) (e.keeps (hlow.mono (by omega))) h.order (by omega) hf hz hl hp
    (by positivity) hε c h.one (Fit.tail h ha hd)
    (correction g B m x y) (Fit.correction_bound h g hm hma x y)
    (watch_fit h ha₀ ha hd hclean x y hy)
    (by positivity : 0 < 1/(B:ℝ)^(4*a-1)) (Fit.fourth B a)
  have heq : en q ≤ 1/((B:ℝ)^(7*a-3))^2 := le_of_pow_le_pow_left₀
    (by decide : 2 ≠ 0) (by positivity) (hcost.trans (Fit.price h ha₀ hd))
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show 8*k*G = 2*(2*k*(2*G)) by ring]
  refine ⟨(B:ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact Fit.unscale h hma heq
  intro i
  change Jet.eval (c • z₃ i - c • z₃ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) (c^1002) *ᵥ e.op *ᵥ F x y) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ F x y) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy0]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ h₀.ne') _

end LogRank.Slope
