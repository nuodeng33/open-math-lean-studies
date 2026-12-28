module

public import LogRank.GradeBasic

/-! Count an alphabet by the weights of its active coordinates. The empty
word contributes one and the sum over every finite word dictionary is at most two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet
open scoped Classical
variable {X Z : Type} {d k b C G M : ℕ} {w : Z → ℕ} {z u : X → Z → ℝ}

def letterMass (b C : ℕ) (w : Z → ℕ) (z : X → Z → ℝ) (a : Z) : ℝ :=
  if Active z a then ((b:ℝ)^(C*w a))⁻¹ else 0

def Width [Fintype Z] (b C : ℕ) (w : Z → ℕ) (z : X → Z → ℝ) : Prop :=
  (∑ a, letterMass b C w z a) ≤ 1/2

theorem letter_mass_nn (b C : ℕ) (w : Z → ℕ) (z : X → Z → ℝ) (a : Z) :
    0 ≤ letterMass b C w z a := by
  unfold letterMass
  split <;> positivity

theorem word_mass_nn (b C : ℕ) (w : Z → ℕ) (z : X → Z → ℝ) (a : Key Z d) :
    0 ≤ Jet.eval (letterMass b C w z) a := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact letter_mass_nn _ _ _ _ _

theorem word_mass_eq (b C : ℕ) (w : Z → ℕ) (z : X → Z → ℝ) (a : Key Z d)
    (h : ∀ l ∈ a.val, Active z l) :
    Jet.eval (letterMass b C w z) a = ((b:ℝ)^(C*wt w a))⁻¹ := by
  unfold Jet.eval wt
  have hl (s : List Z) (hs : ∀ l ∈ s, Active z l) :
      (s.map (letterMass b C w z)).prod = ((b:ℝ)^(C*(s.map w).sum))⁻¹ := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons,List.prod_cons,ih (fun l hx => hs l (List.mem_cons_of_mem _ hx)),
        List.map_cons,List.sum_cons,Nat.mul_add,pow_add,mul_inv,letterMass,
        ite_eq_left (hs i (List.mem_cons_self ..))]
  exact hl a.val h

theorem width_price_drop (hb : 2 ≤ b) (h : 1 ≤ k) :
    ((b:ℝ)^((C+M+6)*k))⁻¹ ≤ ((b:ℝ)^(M+6))⁻¹ * ((b:ℝ)^(C*k))⁻¹ := by
  have hp : 0 < (b:ℝ) := by positivity
  have he : M+6+C*k ≤ (C+M+6)*k := by
    rw [Nat.add_assoc C M 6,Nat.add_mul,Nat.add_comm (C*k)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h) _
  rw [← mul_inv,← pow_add,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) he)

variable [Fintype Z]

theorem Width.mono (h : Width b C w z) (ha : ∀ i, Active u i → Active z i) :
    Width b C w u := by
  refine le_trans (sum_le_sum (s := univ) fun i _ => ?_) h
  by_cases hi : Active u i
  · rw [letterMass,letterMass,ite_eq_left hi,ite_eq_left (ha i hi)]
  rw [letterMass,ite_eq_right hi]
  exact letter_mass_nn _ _ _ _ _

theorem Width.smul (h : Width b C w z) (a : ℝ) : Width b C w (a • z) := by
  apply h.mono
  rintro i ⟨x,hx⟩
  exact ⟨x,fun he => hx (by simp [he])⟩

theorem Width.words (h : Width b C w z) (d : ℕ) :
    (∑ a : Key Z d, Jet.eval (letterMass b C w z) a) ≤ 2 := by
  induction d with
  | zero => rw [key_sum_zero,eval_empty]; norm_num
  | succ d ih =>
    rw [key_sum_succ,eval_empty]
    have he (i : Z) (a : Key Z d) :
        Jet.eval (letterMass b C w z) (prepend d i a) =
          letterMass b C w z i * Jet.eval (letterMass b C w z) a := by
      simp only [Jet.eval,prepend,List.map_cons,List.prod_cons]
    simp only [he,← Finset.mul_sum,← Finset.sum_mul]
    have hg := mul_le_mul h ih
      (sum_nonneg fun a _ => word_mass_nn _ _ _ _ a) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [hg]

theorem width_start (z : X → Z → ℝ) (hb : 2 ≤ b) (hc : Fintype.card Z ≤ b^k) :
    Width b (k+1) (fun _ => 1) z := by
  have hp : 0 < (b:ℝ) := by positivity
  have hh (i : Z) : letterMass b (k+1) (fun _ => 1) z i ≤ ((b:ℝ)^(k+1))⁻¹ := by
    rw [letterMass,Nat.mul_one]
    split <;> first | exact le_rfl | positivity
  apply (sum_le_sum (s := univ) fun i _ => hh i).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity)
    (by norm_num),one_mul,pow_succ]
  exact mul_le_mul (by exact_mod_cast hc) (by exact_mod_cast hb) (by norm_num) (by positivity)

theorem Width.card (h : Width b C w z) (hb : 2 ≤ b) (hw : RangeOK w G) :
    Fintype.card {a : Z // Active z a} ≤ b^(C*G) := by
  have hp : 0 < (b:ℝ) := by positivity
  have he : (∑ i : {a : Z // Active z a}, letterMass b C w z i.val) =
      ∑ i, letterMass b C w z i := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro a ha
      rw [letterMass,ite_eq_right (fun ht => ha ⟨⟨a,ht⟩,rfl⟩)]
    intro i
    rfl
  have hl (i : {a : Z // Active z a}) :
      ((b:ℝ)^(C*G))⁻¹ ≤ letterMass b C w z i.val := by
    rw [letterMass,ite_eq_left i.property,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (Nat.mul_le_mul_left _ (hw _).2))
  have hc := (sum_le_sum (s := univ) fun i _ => hl i).trans
    (he.trans_le (show (∑ i, letterMass b C w z i) ≤ 1 from
      le_trans h (by norm_num : (1:ℝ)/2 ≤ 1)))
  rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hc
  exact_mod_cast hc

end LogRank.Grade
