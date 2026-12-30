module

public import LogRank.ArcRecovery
public import LogRank.WeightTollScale

/-! Use the square-root observation scale with the two independent cutoffs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ArcRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000


theorem obs (h : Settings p s B k c) :
    4 ≤ c^501 ∧ (2:ℝ)^256 * ((2*k:ℕ):ℝ) ≤ (c^501)^2 := by
  have h₀ : (2:ℝ)^256 ≤ c := by
    apply le_of_pow_le_pow_left₀ (by have := h.many; omega : 1000*p ≠ 0) (zero_le_one.trans h.one)
    rw [← h.base,← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 256*(1000*p) ≤ 8192*(34627200*p+3) by omega)).trans h.reserve
  constructor
  · exact le_trans (by linarith only [h.floor] : 4 ≤ c) (le_self_pow₀ h.one (by decide))
  rw [Nat.cast_mul,Nat.cast_ofNat,← pow_mul,show (501:ℕ)*2=1001+1 by decide,pow_succ' c 1001]
  exact mul_le_mul h₀ h.probe (by positivity) (zero_le_one.trans h.one)

def updated (B G : ℕ) (w : Z → ℕ) (c : ℝ) (z : X → Z → ℝ) :=
  Square.inflate (grow B G w c) (c^501 • (c^1002 • z))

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
    (h : Settings p s B k c) (ha₀ : 1 ≤ a) (ha : a ≤ 434) (hkK : k ≤ K)
    (hd : 2*K+2*K+1 ≤ B) (hm : 10 ≤ m) (hma : 16*a ≤ m+3)
    (hn : Normalized g z T B m K x y (F x y))
    (e : Morph w (2*G) z u z' (2*K))
    (hg : 1 ≤ G) (hlow : Low w G (F x y))
    (hclean : Clean e (fun x y => testColumn (F x y) (correction g B m x y))
      U (2*(k:ℝ)) (2*k) (B^a))
    (hy : y ∈ U x) (hy0 : y ∈ T x) :
    Fits g (updated B G u c z') u B (m-(gain a)) (4*K) (65536*G) x y := by
  have ha' : a ≤ 470 := by omega
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero _).trans hn.at_zero
  obtain ⟨hl,hp⟩ := Fit.scale h ha'
  have hL : 1 ≤ c^1002 := one_le_pow₀ h.one
  have h₀ := b_pos h.toParameters.lo
  obtain ⟨hfour,hsmall⟩ := powers h hd ha₀ ha
  let z₂ := c^1002 • z'
  let z₃ := c^501 • z₂
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := Grade.ArcCap.recover_base Square.Fast.Arc.weighted_inverse u (2*G) z₂ x
    (by omega : 2*G ≤ 32768*G) (e.keeps (hlow.mono (by omega))) h.order (by omega) hf hz (obs h).1 (obs h).2 hl hp
    (by positivity) (grow B G u c)
    (WeightToll.scaled h.toParameters.lo hg h.one (Fit.tail h ha' hd)
      (WeightToll.enough h.toParameters.lo ha hd))
    (correction g B m x y) (Fit.correction_bound h g hm hma x y)
    (watch_fit h ha₀ ha' hd hclean x y hy)
    (by positivity : 0 < 1/(B:ℝ)^(4*gain a+1)) hfour hsmall
  have heq : en q ≤ 1/((B:ℝ)^(gain a))^2 := le_of_pow_le_pow_left₀
    (by decide : 2 ≠ 0) (by positivity) (hcost.trans (QuadraticScale.price h a))
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show 65536*G = 2*(32768*G) by ring]
  refine ⟨(B:ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact unscale h ha₀ hma heq
  intro i
  change Jet.eval (Square.inflate (grow B G u c) z₃ i - Square.inflate (grow B G u c) z₃ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) (c^1002) *ᵥ e.op *ᵥ F x y) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ F x y) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy0]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ h₀.ne') _

end LogRank.ArcRun
