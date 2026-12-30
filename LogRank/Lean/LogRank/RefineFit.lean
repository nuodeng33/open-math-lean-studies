module

public import LogRank.RefineFitBudget

/-! Recover each retained sign difference and remove one factor of B^32 from its norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V : Type} {d k m s B G K : ℕ}
set_option exponentiation.threshold 70000

variable [Fintype Z] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {U T : X → Finset Y} {g : X → Y → Bool}

private theorem watch_fit {F : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}
    {e : Morph w G z u z' d} (h : Parameters k s B) (hd : d+d+1 ≤ B)
    (ht : Clean e (fun x y => testColumn (F x y) (a x y)) U (2*(k:ℝ)) (2*k) (B^17))
    (x : X) (y : Y) (hy : y ∈ U x) :
    let p := damp V d ((s:ℝ)^262) *ᵥ e.op *ᵥ F x y
    Watched u G (((s:ℝ)^262) • z') x (concat p p + a x y • p) k (1/(B:ℝ)^260) := by
  intro p j _ hj H hh hp
  have hL := (Fit.scale h).1
  have h₀ : 0 < (s:ℝ)^262 := by have := b_pos h.two; positivity
  have he (i) : (damp V d ((s:ℝ)^262) * H).col i ∈ Grade.pos u G z' x :=
    damp_pos _ _ _ _ h₀.ne' (hp i)
  have ha : (j:ℝ) ≤ (s:ℝ)^262 := le_trans (by exact_mod_cast hj) hL
  have hv := ht x y hy _ hL H hh he j hj ha
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at hv
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (normPrice_pos _)),← mul_assoc] at hv
  exact hv.trans (mul_le_mul (Fit.short h hd)
    (le_add_of_nonneg_left zero_le_one) (Angle.mass_nn H) (sq_nonneg _))

theorem refit {x : X} {y : Y} {F : X → Y → Key Z (2*K) → ℝ}
    (h : Parameters k s B) (hkK : k ≤ K)
    (hd : 2*K+2*K+1 ≤ B) (hm : 10 ≤ m)
    (hn : Normalized g z T (B^32) m K x y (F x y))
    (e : Morph w (2*G) z u z' (2*K)) (hw : RangeOK u (2*G))
    (hg : 1 ≤ G) (hlow : Low w G (F x y))
    (hclean : Clean e (fun x y => testColumn (F x y) (correction g (B^32) m x y))
      U (2*(k:ℝ)) (2*k) (B^17))
    (hy : y ∈ U x) (hy0 : y ∈ T x) :
    Fits g (lift s z') u (B^32) (m-1) (4*K) (8*k*G) x y := by
  have h₂ : 2 ≤ B^32 := h.lo.trans (Nat.le_self_pow (by decide) _)
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero _).trans hn.at_zero
  obtain ⟨hl,hp⟩ := Fit.scale h
  have hL : 1 ≤ (s:ℝ)^262 := one_le_pow₀ (b_one h.two)
  have hR : 1 ≤ (s:ℝ)^132 := one_le_pow₀ (b_one h.two)
  have h₀ := b_pos h.lo
  have hε : 1/(B:ℝ)^260 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (b_one h.lo)) (by positivity)
  let z₂ := ((s:ℝ)^262) • z'
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := Grade.recover u (2*G) z₂ x hw (by omega)
    (e.keeps (hlow.mono (by omega))) h.pos (by omega) hf hz hl hp
    (by positivity) hε _ hR (Fit.tail h hd)
    (correction g (B^32) m x y) (Fit.correction_bound h g hm x y)
    (watch_fit h hd hclean x y hy)
  have heq : en q ≤ 1/(↑(B^32):ℝ)^2 := le_of_pow_le_pow_left₀
    (by decide : 2 ≠ 0) (by positivity) (hcost.trans (Fit.price h hd))
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show 8*k*G = 2*(2*k*(2*G)) by ring]
  refine ⟨(↑(B^32):ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact unscale_energy h₂ (by omega) heq
  intro i
  change Jet.eval ((s:ℝ)^132 • z₂ i - (s:ℝ)^132 • z₂ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) ((s:ℝ)^262) *ᵥ e.op *ᵥ F x y) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ F x y) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [← smul_sub,dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy0]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (b_pos h₂).ne') _

end LogRank.Refine
