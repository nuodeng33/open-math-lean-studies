module

public import LogRank.OrioleScaling

/-! Run the short inverse inside the physical chart selected at the current block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


open WeightToll (grow)
variable [Fintype Z] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {U T : X → Finset Y} {g : X → Y → Bool}

private theorem watch_fit {F : X → Y → Key Z d → ℝ} {t : X → Y → ℝ}
    {e : Morph w G z u z' d} (h : Plan z₀ n p s B k c)
    (ha₀ : 1 ≤ a) (ha : a ≤ n) (hd : d+d+1 ≤ B)
    (ht : Clean e (fun x y => testColumn (F x y) (t x y)) U (2*(k:ℝ)) (2*k) (B^a))
    (x : X) (y : Y) (hy : y ∈ U x) :
    let q := damp V d (c^(n+2)) *ᵥ e.op *ᵥ F x y
    Watched u G (c^(n+2) • z') x (concat q q + t x y • q) k (1/(B:ℝ)^(16*a-4)) := by
  intro q j _ hj H hh hp
  have hL := (h.dilation ha).1
  have h₀ : 0 < c^(n+2) := pow_pos (zero_lt_one.trans_le h.one) _
  have he (i) : (damp V d (c^(n+2)) * H).col i ∈ Grade.pos u G z' x :=
    damp_pos _ _ _ _ h₀.ne' (hp i)
  have hj' : (j:ℝ) ≤ c^(n+2) := le_trans (by exact_mod_cast hj) hL
  have hv := ht x y hy _ hL H hh he j hj hj'
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at hv
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (normPrice_pos _)),← mul_assoc] at hv
  exact hv.trans (mul_le_mul (h.short ha₀ hd)
    (le_add_of_nonneg_left zero_le_one) (Angle.mass_nn H) (sq_nonneg _))

theorem refit {x : X} {y : Y} {F : X → Y → Key Z (2*K) → ℝ}
    (h : Plan z₀ n p s B k c) (hi : Grade.RillCap.Inverse n)
    (hr : Rate n a b) (hkK : k ≤ K)
    (hd : 2*K+2*K+1 ≤ B) (hm : 10 ≤ m) (hma : 16*a ≤ m+3)
    (hn : Normalized g z T B m K x y (F x y))
    (e : Morph w (2*G) z u z' (2*K))
    (hg : 1 ≤ G) (hlow : Low w G (F x y))
    (hclean : Clean e (fun x y => testColumn (F x y) (correction g B m x y))
      U (2*(k:ℝ)) (2*k) (B^a))
    (hy : y ∈ U x) (hy0 : y ∈ T x) :
    Fits g (updated n B G u c z') u B (m-b) (4*K) (grades n*G) x y := by
  have ha₀ := hr.1
  have ha' := hr.2.1
  have hf := (e.energy _).trans hn.energy
  have hz := (e.at_zero _).trans hn.at_zero
  obtain ⟨hl,hp⟩ := h.dilation ha'
  have hL : 1 ≤ c^(n+2) := one_le_pow₀ h.one
  have h₀ := b_pos h.toParameters.lo
  obtain ⟨hfour,hsmall⟩ := h.powers hd hr
  have hs : 2*G ≤ slot n*G := Nat.mul_le_mul_right G ((by decide : 2 ≤ 32768).trans (slot_large h.large))
  let z₂ := c^(n+2) • z'
  let z₃ := c • z₂
  obtain ⟨q,hqlo,hq0,hval,hcost⟩ := Grade.RillCap.recover_base hi u (2*G) z₂ x
    hs (e.keeps (hlow.mono (by omega))) h.order (by omega) hf hz h.high h.bound
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.room) hl hp
    (by positivity) (grow B G u c)
    (grade_scaled h.toParameters.lo hg h.one (h.tail ha' hd)
      (grade_enough h.large h.toParameters.lo (ha'.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n)) hd))
    (correction g B m x y) (h.correction_bound g hm hma x y)
    (watch_fit h ha₀ ha' hd hclean x y hy)
    (by positivity : 0 < 1/(B:ℝ)^(4*b+1)) hfour
    (by positivity : 0 < 1/(B:ℝ)^(4*b+2)) hsmall (h.reserve b)
  have heq : en q ≤ 1/((B:ℝ)^b)^2 := le_of_pow_le_pow_left₀
    (by decide : 2 ≠ 0) (by positivity) (hcost.trans (h.price_gain b))
  rw [show 4*K = 2*K + 2*K by omega]
  rw [show grades n*G = 2*(slot n*G) by unfold grades; ring]
  refine ⟨(B:ℝ)^m • q,?_,?_,hqlo.smul _,?_⟩
  · rw [Pi.smul_apply,hq0,smul_zero]
  · rw [Square.en_factor]
    exact h.unscale hr hma heq
  intro i
  change Jet.eval (Square.inflate (grow B G u c) z₃ i - Square.inflate (grow B G u c) z₃ x) ⬝ᵥ _ = _
  have he : Jet.eval (z₂ i-z₂ x) ⬝ᵥ (damp V (2*K) (c^(n+2)) *ᵥ e.op *ᵥ F x y) =
      Jet.eval (z' i-z' x) ⬝ᵥ (e.op *ᵥ F x y) :=
    (Recoding.enlarge z' (2*K) hL).eval x i _
  rw [dotProduct_smul,smul_eq_mul,hval,he,e.eval,hn.exact_on hy0]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ h₀.ne') _

end LogRank.Oriole
