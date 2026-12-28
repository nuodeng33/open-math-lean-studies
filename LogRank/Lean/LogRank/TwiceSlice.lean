module

public import LogRank.TwiceBase

/-! A slice against a short right argument remains a true moment on every
remaining degree. The squared norm pays only for possible right lengths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset Matrix Jet Square Compression
open scoped Classical

variable {X Z : Type} [Fintype Z] {k d m l : ℕ}

private def jointWord (h : l+k ≤ m) (a : Key Z l) (b : Key Z k) : Key Z m :=
  ⟨a.val ++ b.val,by
    rw [List.length_append]
    exact (Nat.add_le_add a.property b.property).trans h⟩

private def splitCode (Z : Type) (h : l+k ≤ m) :
    (Key Z l × Key Z k) ↪ Fin (k+1) × Key Z m where
  toFun p := (⟨p.2.val.length,Nat.lt_succ_of_le p.2.property⟩,jointWord h p.1 p.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    have hb : b.val.length = y.val.length := congrArg (fun p => p.1.val) he
    have hw : a.val ++ b.val = x.val ++ y.val := congrArg (fun p => p.2.val) he
    have hl := congrArg List.length hw
    rw [List.length_append,List.length_append] at hl
    obtain ⟨h₁,h₂⟩ := List.append_inj hw (by omega)
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

private def joint (h : l+k ≤ m) (v : Key Z m → ℝ) : Matrix (Key Z l) (Key Z k) ℝ :=
  Matrix.of fun a b => v (jointWord h a b)

private theorem joint_mass (h : l+k ≤ m) {v : Key Z m → ℝ} (hn : en v ≤ 1) :
    Angle.mass (joint h v) ≤ (k:ℝ)+1 := by
  have hh := en_embed (splitCode Z h) (fun p => v p.2)
  rw [en_sum,en_sum,Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  rw [Angle.mass_sum]
  apply hh.trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← en_sum,Nat.cast_add,Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) hn

theorem joined_mass {v : Key Z d → ℝ} (hd : k+k ≤ d) (hn : en v ≤ 1) :
    Angle.mass (joined hd v) ≤ (k:ℝ)+1 := joint_mass hd hn

private theorem joint_mem (h : l+k ≤ m) (z : X → Z → ℝ) (x : X)
    {v : Key Z m → ℝ} (hv : v ∈ space z x) (c : Key Z k → ℝ) :
    joint h v *ᵥ c ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    have he : joint h (Jet.eval (z i-z x)) *ᵥ c =
        (Jet.eval (z i-z x) ⬝ᵥ c) • Jet.eval (z i-z x) := by
      funext a
      rw [Pi.smul_apply,smul_eq_mul,mul_comm,dotProduct,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [joint,of_apply,jointWord,Jet.eval,List.map_append,List.prod_append,mul_assoc]
    rw [he]
    exact Submodule.smul_mem _ _ (eval_mem z x i)
  | zero =>
    rw [show joint h (0 : Key Z m → ℝ) = 0 by rfl,zero_mulVec]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [show joint h (v+w) = joint h v + joint h w by rfl,add_mulVec]
    exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    rw [show joint h (a • v) = a • joint h v by rfl,smul_mulVec]
    exact Submodule.smul_mem _ _ hv

theorem moment_slice (hd : k+k ≤ d) (hm : d ≤ m) (h : k ≤ d) (he : k ≤ m-k)
    (z : X → Z → ℝ) (x : X) {v : Key Z m → ℝ} (hv : v ∈ positive z x)
    (hn : en v ≤ 1) (c : Key Z k → ℝ) :
    ∃ w : Key Z (m-k) → ℝ, w ∈ positive z x ∧ en w ≤ ((k:ℝ)+1) * en c ∧
      ∀ u : Key Z k → ℝ, u (empty Z k) = 0 →
        u ⬝ᵥ (joined hd (truncate hm v) *ᵥ c) = u ⬝ᵥ truncate he w := by
  have hlen : m-k+k ≤ m := (Nat.sub_add_cancel (h.trans hm)).le
  let y := joint hlen v *ᵥ c
  refine ⟨Jet.erase y,positive_erase_mem z x (joint_mem hlen z x ((mem_positive z x).mp hv).1 c),
    ?_,?_⟩
  · have heq : Jet.erase y = clean y := by
      funext a
      by_cases ha : a = empty Z (m-k)
      · rw [ha,erase_empty,clean_nil]
      simp [Jet.erase,Jet.one,clean,present,ha]
    rw [heq]
    exact (clean_bound y).trans ((mass_cost (joint hlen v) c).trans
      (mul_le_mul_of_nonneg_right (joint_mass hlen hn) (en_nn c)))
  intro u hu
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = empty Z k
  · rw [ha,hu,zero_mul,zero_mul]
  have han : embed Z he a ≠ empty Z (m-k) := fun hq =>
    ha (Subtype.ext (congrArg (fun w : Key Z (m-k) => w.val) hq))
  change u a * y (embed Z he a) = u a * Jet.erase y (embed Z he a)
  simp [Jet.erase,Jet.one,han]

end LogRank.PairTest
