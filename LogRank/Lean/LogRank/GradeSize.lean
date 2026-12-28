module

public import LogRank.GradeSizeBase

/-! A bounded set of probe columns adds only an additive cost to the
weight exponent, independently of the maximum physical word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet
open scoped Classical
variable {X Z : Type} {d b C G M : ℕ} {w : Z → ℕ} {z : X → Z → ℝ}
    {z' : X → W Z d → ℝ} {S : Finset (Key Z d)}

private theorem width_charge (hb : 2 ≤ b) :
    ((b:ℝ)^(M+6))⁻¹ * (1/2 + (b:ℝ)^M * 2) ≤ 1/2 := by
  have hp : 0 < (b:ℝ) := by positivity
  have h₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hm := one_le_pow₀ (n := M) (show (1:ℝ) ≤ b by linarith)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 6)
    (by positivity : 0 ≤ (b:ℝ)^M)
  rw [inv_mul_le_iff₀ (by positivity),pow_add]
  linarith only [hm,hh]

private theorem width_old (hb : 2 ≤ b) (hw : RangeOK w G)
    (hl : ∀ a, Active z' (.inl a) → Active z a) (a : Z) :
    letterMass b (C+M+6) (next w G) z' (.inl a) ≤
      ((b:ℝ)^(M+6))⁻¹ * letterMass b C w z a := by
  by_cases h : Active z' (.inl a)
  · rw [letterMass,ite_eq_left h,letterMass,ite_eq_left (hl a h)]
    exact width_price_drop hb (hw a).1
  rw [letterMass,ite_eq_right h]
  exact mul_nonneg (by positivity) (letter_mass_nn _ _ _ _ _)

private theorem width_fresh (hb : 2 ≤ b) (hw : RangeOK w G) (hG : 1 ≤ G)
    (hr : ∀ p a, Active z' (.inr (p,a)) →
      p ∈ S ∧ a ≠ empty Z d ∧ wt w a ≤ G ∧ ∀ l ∈ a.val, Active z l)
    (p a : Key Z d) :
    letterMass b (C+M+6) (next w G) z' (.inr (p,a)) ≤
      ((b:ℝ)^(M+6))⁻¹ * (if p ∈ S then Jet.eval (letterMass b C w z) a else 0) := by
  by_cases h : Active z' (.inr (p,a))
  · obtain ⟨hp,ha,hg,hl⟩ := hr p a h
    have he : next w G (.inr (p,a)) = wt w a := by
      rw [next,max_eq_right (wt_nonempty hw ha),min_eq_right hg]
    have hpos := (bounded_next hw hG (.inr (p,a))).1
    rw [letterMass,ite_eq_left h,ite_eq_left hp,word_mass_eq _ _ _ _ a hl,← he]
    exact width_price_drop hb hpos
  rw [letterMass,ite_eq_right h]
  apply mul_nonneg (by positivity)
  split
  · exact word_mass_nn _ _ _ _ _
  exact le_rfl

variable [Fintype Z]

theorem width_next (hw : RangeOK w G) (hG : 1 ≤ G) (hb : 2 ≤ b)
    (h : Width b C w z) (hS : S.card ≤ b^M)
    (hl : ∀ a, Active z' (.inl a) → Active z a)
    (hr : ∀ p a, Active z' (.inr (p,a)) →
      p ∈ S ∧ a ≠ empty Z d ∧ wt w a ≤ G ∧ ∀ l ∈ a.val, Active z l) :
    Width b (C+M+6) (next w G) z' := by
  let q := letterMass b C w z
  let P := letterMass b (C+M+6) (next w G) z'
  let c := ((b:ℝ)^(M+6))⁻¹
  have h₁ : (∑ a : Z, P (.inl a)) ≤ c * ∑ a, q a := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun a _ => width_old hb hw hl a
  have h₂ : (∑ p : Key Z d, ∑ a : Key Z d, P (.inr (p,a))) ≤
      c * ((S.card:ℝ) * ∑ a : Key Z d, Jet.eval q a) := by
    have he : (∑ p : Key Z d, ∑ a : Key Z d,
        c * (if p ∈ S then Jet.eval q a else 0)) =
        c * ((S.card:ℝ) * ∑ a : Key Z d, Jet.eval q a) := by
      rw [sum_comm]
      simp [← Finset.mul_sum,mul_left_comm]
    apply le_trans _ he.le
    exact sum_le_sum fun p _ => sum_le_sum fun a _ => width_fresh hb hw hG hr p a
  unfold Width
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply (add_le_add h₁ h₂).trans
  rw [← mul_add]
  refine le_trans ?_ (width_charge (M := M) hb)
  refine mul_le_mul_of_nonneg_left (add_le_add h ?_) (by unfold c; positivity)
  exact mul_le_mul (by exact_mod_cast hS) (h.words d)
    (sum_nonneg fun a _ => word_mass_nn _ _ _ _ _) (by positivity)

end LogRank.Grade
