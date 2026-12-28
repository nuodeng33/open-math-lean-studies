module

public import LogRank.SquareSlotFixed

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {X Z : Type} {d D : ℕ} {r : Z → ℝ} {ε : ℝ}

def inflate (r : Z → ℝ) (z : X → Z → ℝ) (i : X) : Z → ℝ := r * z i

def attenuate (r : Z → ℝ) (v : Key Z D → ℝ) (a : Key Z D) := v a / Jet.eval r a

theorem eval_ge (hr : ∀ i, 1 ≤ r i) (a : Key Z D) : 1 ≤ Jet.eval r a := by
  refine List.one_le_prod ?_
  intro b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  exact hr _

theorem attenuate_eval (hr : ∀ i, 1 ≤ r i) (z : X → Z → ℝ) (x i : X) :
    attenuate r (Jet.eval (d := D) (inflate r z i - inflate r z x)) = Jet.eval (z i-z x) := by
  funext a
  have ht : 0 < Jet.eval r a := zero_lt_one.trans_le (eval_ge hr _)
  rw [attenuate,div_eq_iff ht.ne',inflate,inflate,← mul_sub,mul_comm]
  exact List.prod_map_mul (f := z i-z x) (g := r) (l := a.val)

theorem attenuate_space (hr : ∀ i, 1 ≤ r i) (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ space (inflate r z) x) : attenuate r v ∈ space z x := by
  rw [space] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [attenuate_eval hr]
    exact eval_mem z x i
  | zero =>
    rw [show attenuate r (0 : Key Z D → ℝ) = 0 by ext; simp [attenuate]]
    exact Submodule.zero_mem _
  | add u w hu hw h₁ h₂ =>
    rw [show attenuate r (u+w) = attenuate r u + attenuate r w by ext; simp [attenuate,add_div]]
    exact Submodule.add_mem _ h₁ h₂
  | smul a u hu h₁ =>
    rw [show attenuate r (a • u) = a • attenuate r u by ext; simp [attenuate,mul_div_assoc]]
    exact Submodule.smul_mem _ _ h₁

def ScaleOK (r : Z → ℝ) (d D : ℕ) (ε : ℝ) : Prop :=
  (∀ i, 1 ≤ r i) ∧
  ∀ a : Key Z D, d < a.val.length → (D:ℝ)+1 ≤ ε^2 * Jet.eval r a ^ 2

theorem scale_constant (R : ℝ) (hr : 1 ≤ R)
    (ht : (D:ℝ)+1 ≤ ε^2 * (R^(d+1))^2) : ScaleOK (fun _ : Z => R) d D ε := by
  refine ⟨fun _ => hr,fun a ha => ht.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : Jet.eval (fun _ : Z => R) a = R ^ a.val.length := by
    change (a.val.map (Function.const Z R)).prod = _
    rw [List.map_const,List.prod_replicate]
  rw [he]
  have hh : 0 ≤ R := zero_le_one.trans hr
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hr ha) _

variable [Fintype Z]

theorem attenuate_en (hr : ∀ i, 1 ≤ r i) (v : Key Z D → ℝ) :
    en (attenuate r v) ≤ en v := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [attenuate,div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (eval_ge hr _))

theorem attenuate_tail (hr : ScaleOK r d D ε) (v : Key Z D → ℝ) (hv : en v ≤ 1) :
    ((D:ℝ)+1)*en (above d (attenuate r v)) ≤ ε^2 := by
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg ε) hv)
  rw [en_sum,en_sum,mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [above]
  split
  · next ha =>
    have ht := zero_lt_one.trans_le (eval_ge hr.1 a)
    rw [attenuate,div_pow,← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    exact (mul_le_mul_of_nonneg_right (hr.2 a ha) (sq_nonneg (v a))).trans_eq
      (by ring)
  · rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity

end LogRank.Square
